"""Pygments style of the published book: the "default" palette with green comments, blue
keywords and teal numbers.  Reconstructed from the published _static/pygments.css."""

from pygments.style import Style
from pygments.token import (Comment, Error, Generic, Keyword, Literal, Name, Number,
                            Operator, String, Text, Whitespace, Token)


class LeanBookStyle(Style):
    background_color = "#f8f8f8"
    highlight_color = "#ffffcc"

    styles = {
        Comment: "#008000 italic",
        Keyword: "#0000ff bold",
        Operator: "#666666",
        Comment.Hashbang: "#008000 italic",
        Comment.Multiline: "#008000 italic",
        Comment.Preproc: "#008000 italic",
        Comment.PreprocFile: "#008000 italic",
        Comment.Single: "#008000 italic",
        Comment.Special: "#008000 italic",
        Generic.Error: "#E40000",
        Keyword.Constant: "#0000ff bold",
        Keyword.Declaration: "#0000ff bold",
        Keyword.Namespace: "#0000ff bold",
        Keyword.Pseudo: "#0000ff bold",
        Keyword.Reserved: "#0000ff bold",
        Keyword.Type: "#0000ff bold",
        Number: "#036682",
        Operator.Word: "#666666",
        Number.Bin: "#036682",
        Number.Float: "#036682",
        Number.Hex: "#036682",
        Number.Integer: "#036682",
        Number.Oct: "#036682",
        String.Doc: "#008000 italic",
        Number.Integer.Long: "#036682",
    }
