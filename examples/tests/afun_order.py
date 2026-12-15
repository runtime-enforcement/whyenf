def capitalised(rows):
    # One output row (s, w) per capitalised word w of each input text s.
    return [(s, w) for (s,) in rows for w in s.split() if w[:1].isupper()]
