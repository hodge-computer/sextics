"""Search the remaining type of Frobenius-stable diagonal orbit."""

from good import enumerate_F5

assert __debug__
if __name__ == "__main__":
    assert enumerate_F5(twist=2) == []
    print("No rank survivors with f, h in sqrt(2) times the four prime-field units.")
