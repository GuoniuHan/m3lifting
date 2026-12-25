# Lifting modulo 4 and the Hankel determinants of Mahler products

**Guo-Niu Han**, December 25, 2026

**Status: draft (December 2026).** The proofs have not yet been fully checked by the
author; this will be done before journal submission. The results and proofs were
first written with the help of the AI assistant Claude (see the section "Use of AI"
of the paper).

## Abstract

Let ρ be a polynomial with integer coefficients and constant term 1, and let H_n be
the Hankel determinants of the Mahler product ∏_{k≥0} ρ(x^{2^k}). For many
polynomials ρ the 2-adic valuation of H_n seems to be equal to n−h, or to n−h+1
when n belongs to certain residue classes, with h ∈ {1, 2}; in particular, no H_n
vanishes. We prove a criterion which decides whether such a law holds for all n,
when ρ modulo 2 has degree at most 2 and a certain continued fraction modulo 2 is
purely periodic with small exponents. The criterion is a finite computation in a
finite algebra over the field F_2(y); it implies that the law holds for all n as
soon as it holds for n up to an explicit bound. The main point is that the quadratic
series which occurs in the lifting modulo 4 takes rational values at the points
where the residues are computed. For a given class of ρ modulo 4, the criterion is
a system of linear equations modulo 2 on the next binary digits of the coefficients
of ρ. We apply it to the 256 classes modulo 4 of degree at most 6, and we give an
explicit version for the polynomials ρ ≡ 1 + 2x^N (mod 4), N ≥ 3.

## Files

| file | content |
|---|---|
| [`m3lifting.pdf`](m3lifting.pdf) | the paper (18 pages) |
| [`m3lifting.tex`](m3lifting.tex) | its LaTeX source (standalone: standard packages, bibliography included) |
| [`m3certificate.sage`](m3certificate.sage) | the program used in the paper (standalone SageMath script) |
| [`m3certificate.out`](m3certificate.out) | output of `sage m3certificate.sage` (Theorem 1.3) |
| [`m3certificate_classify.out`](m3certificate_classify.out) | output of `sage m3certificate.sage classify` (Theorem 1.4) |
| [`m3certificate_stern.out`](m3certificate_stern.out) | output of `sage m3certificate.sage stern` (Proposition 10.4) |
| [`m3certificate_example.out`](m3certificate_example.out) | output of `sage m3certificate.sage example` (Section 9) |

## The program

The computation is exact: over Q(x), F_2(x), F_2(y), in the algebra
K = F_2(y)[X]/(V) of the paper, and with integers modulo 4 and 64. No floating
point or random choice is used. The script was tested with SageMath 10.10.

```
sage m3certificate.sage              # Theorem 1.3: Tables 1 and 2 (the 30 polynomials)   (about 15 s)
sage m3certificate.sage classify     # Theorem 1.4: the 256 classes modulo 4               (about 5 min)
sage m3certificate.sage stern        # Proposition 10.4: the class of 1 + x + x^2           (a few seconds)
sage m3certificate.sage example      # Section 9: the intermediate results for 1 - x^2 - 2x^3 (a few seconds)
PART=i/n sage m3certificate.sage [classify]   # only the polynomials number i, i+n, i+2n, ... (n parts in parallel)
```

Every statement that a proof needs is checked by an `assert`; a failure stops the program.

### How the hypothesis (H) and the H-fraction are proved

The program computes the H-fraction of the reduction of the grafted series Φ from
finitely many coefficients, and guesses its period. The guess is then proved: the
program checks that the periodic H-fraction satisfies the quadratic equation of
Φ modulo 2 (Lemma 4.2), which has only one solution in F_2[[x]]. This is
equivalent to the three relations of Lemma 5.1(a), which are also checked. The
conditions k_j ≤ 2, deg a_1 < T' and the separability of V are then checked
directly.

### `sage m3certificate.sage`: Theorem 1.3

For each of the 30 polynomials ρ_* of Table 1, the program

* computes the data of Table 2: h, the exponents k_j, the polynomials U_j, the
  trace a, the integer E, the period T and the degrees d_c of the relations (7.8);
* checks Lemma 5.1(a) and the hypothesis (H), the test of Lemma 7.3 for every
  additive polynomial Π_c, and Θ_c(ρ_*) = 0 for every gap class c; by Theorem 1.1
  the law of Table 1 then holds;
* proves the law a second time with Theorem 1.2: it builds the finite automaton of
  Section 8 and computes the numbers D_j for j < 2^{k_0} modulo 4;
* computes the elements M_{c,i}, 1 ≤ i ≤ 8, and prints the equations of Table 2 in
  reduced echelon form (`s_i` stands for σ_i).

The output ends with

```
30 polynomials certified
```

### `sage m3certificate.sage classify`: Theorem 1.4

For each of the 256 classes ρ_0 modulo 4 (a line gives the coefficients of
1, x, …, x^6 in {0, 1, 2, 3}), the program finds the type (a)–(d) as in the proof
of Theorem 1.4. For a class of type (a) it prints the polynomial τ^* of least degree
found, and the sizes and depths of the automata of Theorem 1.2 which prove the law
for ρ_0 + 4τ^*. The output ends with the table of Theorem 1.4.

### `sage m3certificate.sage stern` and `example`

The mode `stern` gives the four conditions of Proposition 10.4 and proves the law
again for 1 + x + x^2 + 4x^6 + 4x^7 with Theorem 1.2. The mode `example` prints the
intermediate results of Section 9 (A_0, …, A_3, κ, I_1, J_1, the traces, ν_1 and
Θ_1 = 0); that section can be checked by hand, and the program is not needed there.

### Notation

The comments of the program use the notation of the paper. A polynomial ρ is given
by the list of its coefficients. The variable x over Q is called `t`. An element
u + vΓ̄ of the field L = F_2(x, Γ̄) is stored as the pair (u, v).

## License and citation

The program `m3certificate.sage` is released under the MIT License (see
[`LICENSE`](LICENSE)). The paper (`m3lifting.tex`, `m3lifting.pdf`) is not
covered by this license: © 2026 Guo-Niu Han, all rights reserved.

If you use the program, please cite the paper: G.-N. Han, *Lifting modulo 4 and
the Hankel determinants of Mahler products*, preprint, 2026.
