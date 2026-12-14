"""No coordinate-monomial correction when the three D columns have pure rank two."""

from rank import Q, X, minors2, pure_rows, unit

if __name__ == "__main__":
    for j in (1, 2, 3):
        cols = [i for i in range(4) if i != j]
        eq = Q[-1] + [X[i][k] for i in pure_rows for k in cols] + minors2(X, cols)
        print("Monomial correction index", j - 1)
        unit(eq)
