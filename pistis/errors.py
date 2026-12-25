"""Exceptions shared by the parser, the kernel and the command line."""


class PistisError(Exception):
    """Base class for every error pistis reports deliberately."""

    def __init__(self, message, where=None):
        super().__init__(message)
        self.message = message
        self.where = where

    def __str__(self):
        if self.where:
            return "%s: %s" % (self.where, self.message)
        return self.message


class ParseError(PistisError):
    """The input text is not a well-formed program."""

    def __init__(self, message, line, column, source="<text>"):
        super().__init__(message)
        self.line = line
        self.column = column
        self.source = source

    def location(self):
        return "%s:%d:%d" % (self.source, self.line, self.column)

    def __str__(self):
        return "%s: %s" % (self.location(), self.message)


class CheckError(PistisError):
    """The program is syntactically fine but a declaration does not check."""


class UsageError(PistisError):
    """The command line could not be understood."""


class InternalError(PistisError):
    """A bug in pistis itself; never caused by user input."""
