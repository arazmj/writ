//! A minimal JSON reader and writer: enough to talk to a model endpoint.

#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    pub fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Obj(fields) => fields.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn at(&self, index: usize) -> Option<&Json> {
        match self {
            Json::Arr(items) => items.get(index),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Json::Num(n) if *n >= 0.0 => Some(*n as u64),
            _ => None,
        }
    }

    pub fn render(&self) -> String {
        match self {
            Json::Null => "null".to_string(),
            Json::Bool(b) => b.to_string(),
            Json::Num(n) if n.fract() == 0.0 && n.abs() < 1e15 => format!("{}", *n as i64),
            Json::Num(n) => format!("{}", n),
            Json::Str(s) => quote(s),
            Json::Arr(items) => format!("[{}]", items.iter().map(Json::render).collect::<Vec<_>>().join(",")),
            Json::Obj(fields) => format!("{{{}}}", fields.iter().map(|(k, v)| format!("{}:{}", quote(k), v.render())).collect::<Vec<_>>().join(",")),
        }
    }

    pub fn parse(text: &str) -> Result<Json, String> {
        let chars: Vec<char> = text.chars().collect();
        let mut pos = 0;
        let value = parse_value(&chars, &mut pos, 0)?;
        skip_space(&chars, &mut pos);
        if pos != chars.len() {
            return Err(format!("unexpected text after the JSON value at offset {}", pos));
        }
        Ok(value)
    }
}

/// A JSON string literal for `s`.
pub fn quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn skip_space(chars: &[char], pos: &mut usize) {
    while *pos < chars.len() && chars[*pos].is_whitespace() {
        *pos += 1;
    }
}

fn parse_value(chars: &[char], pos: &mut usize, depth: u32) -> Result<Json, String> {
    if depth > 200 {
        return Err("JSON is nested too deeply".to_string());
    }
    skip_space(chars, pos);
    let Some(&c) = chars.get(*pos) else { return Err("unexpected end of JSON".to_string()) };
    match c {
        '{' => {
            *pos += 1;
            let mut fields = Vec::new();
            loop {
                skip_space(chars, pos);
                if chars.get(*pos) == Some(&'}') {
                    *pos += 1;
                    return Ok(Json::Obj(fields));
                }
                if !fields.is_empty() {
                    expect(chars, pos, ',')?;
                    skip_space(chars, pos);
                }
                let key = parse_string(chars, pos)?;
                skip_space(chars, pos);
                expect(chars, pos, ':')?;
                fields.push((key, parse_value(chars, pos, depth + 1)?));
            }
        }
        '[' => {
            *pos += 1;
            let mut items = Vec::new();
            loop {
                skip_space(chars, pos);
                if chars.get(*pos) == Some(&']') {
                    *pos += 1;
                    return Ok(Json::Arr(items));
                }
                if !items.is_empty() {
                    expect(chars, pos, ',')?;
                }
                items.push(parse_value(chars, pos, depth + 1)?);
            }
        }
        '"' => Ok(Json::Str(parse_string(chars, pos)?)),
        _ => {
            let start = *pos;
            while *pos < chars.len() && !matches!(chars[*pos], ',' | '}' | ']') && !chars[*pos].is_whitespace() {
                *pos += 1;
            }
            let word: String = chars[start..*pos].iter().collect();
            match word.as_str() {
                "null" => Ok(Json::Null),
                "true" => Ok(Json::Bool(true)),
                "false" => Ok(Json::Bool(false)),
                _ => word.parse::<f64>().map(Json::Num).map_err(|_| format!("unexpected `{}` in JSON at offset {}", word, start)),
            }
        }
    }
}

fn expect(chars: &[char], pos: &mut usize, want: char) -> Result<(), String> {
    if chars.get(*pos) == Some(&want) {
        *pos += 1;
        Ok(())
    } else {
        Err(format!("expected `{}` in JSON at offset {}", want, pos))
    }
}

fn parse_string(chars: &[char], pos: &mut usize) -> Result<String, String> {
    expect(chars, pos, '"')?;
    let mut out = String::new();
    let hex4 = |chars: &[char], at: usize| -> Result<u32, String> {
        let digits: String = chars.get(at..at + 4).ok_or("truncated \\u escape in JSON")?.iter().collect();
        u32::from_str_radix(&digits, 16).map_err(|_| "bad \\u escape in JSON".to_string())
    };
    loop {
        let Some(&c) = chars.get(*pos) else { return Err("unterminated string in JSON".to_string()) };
        *pos += 1;
        match c {
            '"' => return Ok(out),
            '\\' => {
                let Some(&e) = chars.get(*pos) else { return Err("unterminated string in JSON".to_string()) };
                *pos += 1;
                match e {
                    'n' => out.push('\n'),
                    't' => out.push('\t'),
                    'r' => out.push('\r'),
                    'b' => out.push('\u{8}'),
                    'f' => out.push('\u{c}'),
                    'u' => {
                        let mut code = hex4(chars, *pos)?;
                        *pos += 4;
                        // A surrogate pair encodes one character beyond the basic plane.
                        if (0xD800..0xDC00).contains(&code) && chars.get(*pos) == Some(&'\\') && chars.get(*pos + 1) == Some(&'u') {
                            let low = hex4(chars, *pos + 2)?;
                            if (0xDC00..0xE000).contains(&low) {
                                code = 0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00);
                                *pos += 6;
                            }
                        }
                        out.push(char::from_u32(code).unwrap_or('\u{fffd}'));
                    }
                    other => out.push(other),
                }
            }
            c => out.push(c),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_a_chat_completion() {
        let text = r#"{"id":"x","choices":[{"index":0,"message":{"role":"assistant","content":"```writ\nx + 1\n```"},"finish_reason":"stop"}],
            "usage":{"prompt_tokens":812,"completion_tokens":9,"total_tokens":821}}"#;
        let json = Json::parse(text).unwrap();
        let content = json.get("choices").and_then(|c| c.at(0)).and_then(|c| c.get("message")).and_then(|m| m.get("content")).and_then(Json::as_str);
        assert_eq!(content, Some("```writ\nx + 1\n```"));
        assert_eq!(json.get("usage").and_then(|u| u.get("prompt_tokens")).and_then(Json::as_u64), Some(812));
    }

    #[test]
    fn round_trips_strings_and_structure() {
        let tricky = "tab\t quote\" slash\\ newline\n unicode é 😀 control\u{1}";
        assert_eq!(Json::parse(&quote(tricky)).unwrap(), Json::Str(tricky.to_string()));
        assert_eq!(Json::parse(r#""\ud83d\ude00 \u00e9""#).unwrap(), Json::Str("😀 é".to_string()));
        let value = Json::Obj(vec![("a".into(), Json::Arr(vec![Json::Num(1.0), Json::Num(-2.5), Json::Null, Json::Bool(true)])), ("b".into(), Json::Obj(vec![]))]);
        assert_eq!(value.render(), r#"{"a":[1,-2.5,null,true],"b":{}}"#);
        assert_eq!(Json::parse(&value.render()).unwrap(), value);
    }

    #[test]
    fn rejects_malformed_input() {
        for bad in ["", "{", "[1,", "{\"a\" 1}", "\"abc", "nul", "[1] x", "{\"a\":}"] {
            assert!(Json::parse(bad).is_err(), "{bad:?}");
        }
    }
}
