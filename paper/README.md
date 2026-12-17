# Martinet’s question on 2-class towers of imaginary quadratic fields

[Read the paper](martinet.pdf) or start from [the LaTeX source](martinet.tex).

The paper proves that the least rank forcing an infinite Hilbert 2-class
field tower for imaginary quadratic fields is five. The finite example
of discriminant −766227 belongs to an infinite family with tower length
exactly three. Sections 2 and 3 prove finiteness, and Sections 4 through
6 determine the length. The last two sections treat the density of the
family and three other residue patterns.

## Scope of the formal verification

For the field of discriminant −766227, `Martinet.counterexample` in
[Martinet.lean](../Martinet.lean) proves that the class group modulo
squares has order 16 and the maximal unramified Galois 2-extension is
finite with Galois group of derived length at most three.
`Martinet.field_result` gives the rank four explicitly.
[`Martinet.card_twoTorsion`](../Martinet/Rank.lean) counts the 16
elements killed by squaring. The paper combines this example with
the classical upper bound to determine the threshold. The exact
length, group structure and family results are proved in the paper.

## Building the PDF

Use pdfLaTeX with the AMS article class, Latin Modern fonts, amssymb,
mathtools, booktabs, microtype, geometry, xcolor and hyperref. All
included source files are in this directory. The bibliography is part
of the source. From this directory, run the following command three
times to resolve references and PDF bookmarks.

~~~sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error martinet.tex
~~~

This produces `martinet.pdf`. The supplied PDF was built with pdfTeX
1.40.29 from TeX Live 2026. The source omits timestamps and trailer
identifiers. Byte-for-byte reproduction also depends on the exact TeX
installation, packages and fonts.
