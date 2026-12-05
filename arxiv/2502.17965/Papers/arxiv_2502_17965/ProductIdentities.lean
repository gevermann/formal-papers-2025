module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gurninder Singh Sandhu, Nadeem Ur Rehman,
   "On derivations and semiprime ideal of rings", arXiv:2502.17965,
   https://arxiv.org/abs/2502.17965. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gurninder Singh Sandhu and Nadeem Ur Rehman,
"On derivations and semiprime ideal of rings", arXiv:2502.17965 (2025-11-26),
https://arxiv.org/abs/2502.17965. Original paper copyright (c) 2025 Gurninder Singh Sandhu and
Nadeem Ur Rehman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied.
See Papers/arxiv_2502_17965/README.md.
-/

public import Papers.arxiv_2502_17965.VukmanCommuting

import Mathlib.Tactic.NoncommRing

/-!
# Semiprime-Ideal Commuting Derivations Under Multiplicative Differential Identities

This module formalizes the semiprime-ideal commuting derivation theorems for multiplicative
commutator identities from Section 2 of Sandhu and Rehman (`arXiv:2502.17965`, 2025-11-26).

Given an associative (possibly non-unital) ring $R$, a two-sided ideal $I$, a semiprime two-sided
ideal $T$ with $R / T$ $2$-torsion-free, and a derivation $d : R \to R$ (without assuming
$d(I) \subseteq I$), $d$ is $T$-commuting on $I$ (`Ring.IsIdealCommutingOn d T I`) under any of
$\lbrack d(x), x \rbrack x \in T$, $\lbrack d(d(x)), x \rbrack x \in T$,
$\lbrack d(x), x \rbrack d(x) \in T$, or $d(x) \lbrack d(x), x \rbrack \in T$ on $I$. The
semiprime-ring Bell--Martindale corollary, hypothesis-sharpness counterexamples, and joint
non-degenerate witness live in `Papers.arxiv_2502_17965.SemiprimeWitnesses`.

## Main declarations

- `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_mul_mem`,
  `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_mul_mem'`: $T$-commuting property on
  $I$ from $\lbrack d(x), x \rbrack x \in T$.
- `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_apply_apply_mul_mem`,
  `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_apply_apply_mul_mem'`: $T$-commuting
  property on $I$ from $\lbrack d(d(x)), x \rbrack x \in T$.
- `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_mul_apply_mem`,
  `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_mul_apply_mem'`: $T$-commuting
  property on $I$ from $\lbrack d(x), x \rbrack d(x) \in T$ (semiprime-ideal Cheng theorem).
- `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_apply_mul_lie_mem`,
  `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_apply_mul_lie_mem'`: $T$-commuting
  property on $I$ from $d(x) \lbrack d(x), x \rbrack \in T$ via opposite-ring duality on
  $R^{\mathrm{mop}}$.

## Source correspondence

- `arXiv:2502.17965`, `\label{lem-2.1}` (`arXiv.tex`, lines 286--325):
  `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_mul_mem`,
  `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_mul_mem'`.
- `arXiv:2502.17965`, `\label{lem-2}` (`arXiv.tex`, lines 327--370):
  `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_apply_apply_mul_mem`,
  `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_apply_apply_mul_mem'`.
- `arXiv:2502.17965`, `\label{thm-3}` (`arXiv.tex`, lines 373--526):
  `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_mul_apply_mem`,
  `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_mul_apply_mem'`.
- `arXiv:2502.17965`, `\label{thm-4}` (`arXiv.tex`, lines 528--533):
  `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_apply_mul_lie_mem`,
  `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_apply_mul_lie_mem'`.

## Formalization Notes

- **Formalization note and statement discrepancy on $\mathrm{char}(R / T) \neq 2$ in
  `\label{lem-2.1}`, and `\label{thm-4}`**: For a semiprime
  ideal $T$ that is not prime, $R / T$ can have characteristic $0 \neq 2$ while admitting nonzero
  $2$-torsion. In `\label{lem-2}`, literal $\mathrm{ringChar}(R / T) \neq 2$ fails on
  $R = M_2(\mathbb{Z} / 2\mathbb{Z}) \times \mathbb{Q}$ (formalized in
  `Papers.arxiv_2502_17965.SemiprimeWitnesses`). We formalize $\mathrm{char}(R / T) \neq 2$ as
  $2$-torsion-freeness of $R / T$, and omit the unused hypotheses $I \neq \bot$ and $T \subsetneq I$
  (printed $P \subsetneq I$ at `arXiv.tex:328`).
-/

public section

namespace Papers.arxiv_2502_17965

open RingDerivation

section SemiprimeIdealIdentities

variable {R : Type*} [NonUnitalRing R]

private lemma lie_mem_left {I : TwoSidedIdeal R} {x : R} (hx : x ∈ I) (r : R) : ⁅x, r⁆ ∈ I := by
  rw [Ring.lie_def]; exact I.sub_mem (I.mul_mem_right x r hx) (I.mul_mem_left r x hx)

private lemma lie_mem_right {I : TwoSidedIdeal R} (r : R) {x : R} (hx : x ∈ I) : ⁅r, x⁆ ∈ I := by
  rw [Ring.lie_def]; exact I.sub_mem (I.mul_mem_left r x hx) (I.mul_mem_right x r hx)

private lemma mem_of_two_nsmul_mem {T : TwoSidedIdeal R}
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0) {a : R} (ha : (2 : ℕ) • a ∈ T) : a ∈ T := by
  rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem] at ha ⊢
  exact hchar _ (by rwa [← map_nsmul])

private lemma quotient_two_torsion_free {T : TwoSidedIdeal R}
    (hchar : ∀ x : R, (2 : ℕ) • x ∈ T → x ∈ T) (x : R ⧸ T) (hx : (2 : ℕ) • x = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective T x
  rw [← map_nsmul, TwoSidedIdeal.Quotient.eq_zero_iff_mem] at hx
  exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (hchar a hx)

private lemma polarize_cubic {I T : TwoSidedIdeal R}
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (f : R → R) (hf : ∀ z ∈ I, f z ∈ T) {x y p : R} (hx : x ∈ I) (hy : y ∈ I)
    (hid : (2 : ℕ) • p = f (x + y) + f (-x + y) - (2 : ℕ) • f y) : p ∈ T := by
  refine mem_of_two_nsmul_mem hchar ?_; rw [hid]
  exact T.sub_mem (T.add_mem (hf (x + y) (I.add_mem hx hy))
    (hf (-x + y) (I.add_mem (I.neg_mem hx) hy))) (T.nsmul_mem 2 (hf y hy))

private lemma mem_of_triple_sandwiched {I T : TwoSidedIdeal R} [hT : T.IsSemiprime] {b : R}
    (hbI : b ∈ I) (hb : ∀ y ∈ I, ∀ z ∈ I, b * y * b * z * b ∈ T) : b ∈ T := by
  refine hT.mem_of_forall_mem_mul_mul_mem hbI fun u hu ↦ ?_
  have hbuI : b * u * b ∈ I := I.mul_mem_right (b * u) b (I.mul_mem_left b u hu)
  refine hT.mem_of_forall_mem_mul_mul_mem hbuI fun s _ ↦ ?_
  simpa only [mul_assoc] using
    hb u hu (s * b * u) (I.mul_mem_right (s * b) u (I.mul_mem_left s b hbI))

/-! ### 1. Semiprime-ideal commuting property under $\lbrack d(x), x \rbrack x \in T$ -/

private lemma lem28_u2 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d x, x⁆ * x ∈ T) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    ⁅d y, x⁆ * x + ⁅d x, y⁆ * x + ⁅d x, x⁆ * y ∈ T :=
  polarize_cubic hchar (fun z ↦ ⁅d z, z⁆ * z) h hx hy
    (by noncomm_ring [Ring.lie_def, map_add, map_neg])

private lemma lem28_u4 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d x, x⁆ * x ∈ T) {x : R} (y : R) {w : R} (hx : x ∈ I) (hw : w ∈ I) :
    ⁅d y, x⁆ * w * x + d y * ⁅w, x⁆ * x - y * ⁅d x, x⁆ * w + ⁅y, x⁆ * d w * x +
      ⁅d x, y⁆ * w * x + ⁅d x, x⁆ * y * w ∈ T := by
  have hid : ⁅d y, x⁆ * w * x + d y * ⁅w, x⁆ * x - y * ⁅d x, x⁆ * w + ⁅y, x⁆ * d w * x +
      ⁅d x, y⁆ * w * x + ⁅d x, x⁆ * y * w =
      (⁅d (y * w), x⁆ * x + ⁅d x, y * w⁆ * x + ⁅d x, x⁆ * (y * w)) -
      y * (⁅d w, x⁆ * x + ⁅d x, w⁆ * x + ⁅d x, x⁆ * w) := by noncomm_ring [Ring.lie_def, d.leibniz]
  rw [hid]
  exact T.sub_mem (lem28_u2 d hchar h hx (I.mul_mem_left y w hw))
    (T.mul_mem_left y _ (lem28_u2 d hchar h hx hw))

private lemma lem28_u5 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d x, x⁆ * x ∈ T) {x : R} (y : R) {w : R} (hx : x ∈ I) (hw : w ∈ I) :
    d x * ⁅y, x⁆ * w * x + (2 : ℕ) • (⁅d x, x⁆ * y * w * x) + d x * y * ⁅w, x⁆ * x -
      x * ⁅d x, x⁆ * y * w ∈ T := by
  have hid : d x * ⁅y, x⁆ * w * x + (2 : ℕ) • (⁅d x, x⁆ * y * w * x) +
      d x * y * ⁅w, x⁆ * x - x * ⁅d x, x⁆ * y * w =
      (⁅d (x * y), x⁆ * w * x + d (x * y) * ⁅w, x⁆ * x - (x * y) * ⁅d x, x⁆ * w +
        ⁅x * y, x⁆ * d w * x + ⁅d x, x * y⁆ * w * x + ⁅d x, x⁆ * (x * y) * w) -
      x * (⁅d y, x⁆ * w * x + d y * ⁅w, x⁆ * x - y * ⁅d x, x⁆ * w + ⁅y, x⁆ * d w * x +
        ⁅d x, y⁆ * w * x + ⁅d x, x⁆ * y * w) -
      (⁅d x, x⁆ * x) * (y * w) := by noncomm_ring [Ring.lie_def, d.leibniz]
  rw [hid]
  exact T.sub_mem (T.sub_mem (lem28_u4 d hchar h (x * y) hx hw)
    (T.mul_mem_left x _ (lem28_u4 d hchar h y hx hw))) (T.mul_mem_right _ (y * w) (h x hx))

/-- If $T$ is a semiprime two-sided ideal of a possibly non-unital associative ring $R$ such that
$R / T$ is $2$-torsion-free, and a derivation $d : R \to R$ satisfies
$\lbrack d(x), x \rbrack x \in T$ for every element $x$ of a two-sided ideal $I$, then $d$ is
$T$-commuting on $I$. -/
theorem isIdealCommutingOn_of_forall_lie_mul_mem (I T : TwoSidedIdeal R) [hT : T.IsSemiprime]
    (d : RingDerivation R) (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d x, x⁆ * x ∈ T) :
    Ring.IsIdealCommutingOn d T I := by
  refine isIdealCommutingOn_of_forall_lie_lie_mem I T d hchar fun x hx ↦ ?_
  let a : R := ⁅d x, x⁆
  have hxaI : x * a ∈ I := I.mul_mem_right x a hx
  have hxa : x * a ∈ T := hT.mem_of_forall_mem_mul_mul_mem hxaI fun y _ ↦ by
    have hid : (x * a) * y * (x * a) =
        (d x * ⁅y, x⁆ * x + (2 : ℕ) • (a * y * x) - d x * y * x * x + d x * y * ⁅x, x⁆) * (a * x) +
        (d x * y * x) * (a * x) * x -
        (d x * ⁅y, x⁆ * (x * a) * x + (2 : ℕ) • (a * y * (x * a) * x) +
          d x * y * ⁅x * a, x⁆ * x - x * a * y * (x * a)) := by noncomm_ring [Ring.lie_def]
    rw [hid]
    exact T.sub_mem (T.add_mem (T.mul_mem_left _ (a * x) (h x hx))
      (T.mul_mem_right _ x (T.mul_mem_left (d x * y * x) (a * x) (h x hx))))
      (lem28_u5 d hchar h y hx hxaI)
  rw [Ring.lie_def]; exact T.sub_mem (h x hx) hxa

/-- Elementwise $2$-torsion-free formulation of
`Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_mul_mem`: if
$(2 : \mathbb{N}) \bullet x \in T$ implies $x \in T$ for all $x \in R$, and
$\lbrack d(x), x \rbrack x \in T$ for all $x \in I$, then $d$ is $T$-commuting on $I$. -/
theorem isIdealCommutingOn_of_forall_lie_mul_mem' (I T : TwoSidedIdeal R) [T.IsSemiprime]
    (d : RingDerivation R) (hchar : ∀ x : R, (2 : ℕ) • x ∈ T → x ∈ T)
    (h : ∀ x ∈ I, ⁅d x, x⁆ * x ∈ T) :
    Ring.IsIdealCommutingOn d T I :=
  isIdealCommutingOn_of_forall_lie_mul_mem I T d (quotient_two_torsion_free hchar) h

/-! ### 2. Semiprime-ideal commuting property under $\lbrack d(d(x)), x \rbrack x \in T$ -/

private lemma lem29_l1 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d (d x), x⁆ * x ∈ T) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    ⁅d (d x), y⁆ * x + ⁅d (d y), x⁆ * x + ⁅d (d x), x⁆ * y ∈ T :=
  polarize_cubic hchar (fun z ↦ ⁅d (d z), z⁆ * z) h hx hy
    (by noncomm_ring [Ring.lie_def, map_add, map_neg])

private lemma lem29_l2 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d (d x), x⁆ * x ∈ T) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    ⁅y, x⁆ * d (d x) * x + (2 : ℕ) • (⁅d y * d x, x⁆ * x) ∈ T := by
  have hid : ⁅y, x⁆ * d (d x) * x + (2 : ℕ) • (⁅d y * d x, x⁆ * x) =
      (⁅d (d x), y * x⁆ * x + ⁅d (d (y * x)), x⁆ * x + ⁅d (d x), x⁆ * (y * x)) -
      (⁅d (d x), y⁆ * x + ⁅d (d y), x⁆ * x + ⁅d (d x), x⁆ * y) * x -
      (2 : ℕ) • (y * (⁅d (d x), x⁆ * x)) := by noncomm_ring [Ring.lie_def, d.leibniz, map_add]
  rw [hid]
  exact T.sub_mem (T.sub_mem (lem29_l1 d hchar h hx (I.mul_mem_left y x hx))
    (T.mul_mem_right _ x (lem29_l1 d hchar h hx hy)))
    (T.nsmul_mem 2 (T.mul_mem_left y _ (h x hx)))

private lemma lem29_l3 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d (d x), x⁆ * x ∈ T) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    ⁅d x, x⁆ * y * d x * x + d x * ⁅y, x⁆ * d x * x + d x * y * ⁅d x, x⁆ * x ∈ T := by
  refine mem_of_two_nsmul_mem hchar ?_
  have hid : (2 : ℕ) •
      (⁅d x, x⁆ * y * d x * x + d x * ⁅y, x⁆ * d x * x + d x * y * ⁅d x, x⁆ * x) =
      (⁅x * y, x⁆ * d (d x) * x + (2 : ℕ) • (⁅d (x * y) * d x, x⁆ * x)) -
      x * (⁅y, x⁆ * d (d x) * x + (2 : ℕ) • (⁅d y * d x, x⁆ * x)) := by
    noncomm_ring [Ring.lie_def, d.leibniz]
  rw [hid]
  exact T.sub_mem (lem29_l2 d hchar h hx (I.mul_mem_left x y hy))
    (T.mul_mem_left x _ (lem29_l2 d hchar h hx hy))

private lemma lem29_step4 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d (d x), x⁆ * x ∈ T) {x y t : R} (hx : x ∈ I) (hy : y ∈ I) (ht : t ∈ I) :
    d x * y * ⁅d x, x⁆ * x * t * d x * x ∈ T := by
  have hq : ∀ s ∈ I, (⁅d x, x⁆ * y * d x + d x * ⁅y, x⁆ * d x + d x * y * ⁅d x, x⁆) *
      s * d x * x - d x * y * ⁅d x, x⁆ * s * d x * x ∈ T := fun s hs ↦ by
    have hid : (⁅d x, x⁆ * y * d x + d x * ⁅y, x⁆ * d x + d x * y * ⁅d x, x⁆) * s * d x * x -
        d x * y * ⁅d x, x⁆ * s * d x * x =
        (⁅d x, x⁆ * (y * d x * s) * d x * x + d x * ⁅y * d x * s, x⁆ * d x * x +
          d x * (y * d x * s) * ⁅d x, x⁆ * x) -
        (d x * y) * (⁅d x, x⁆ * s * d x * x + d x * ⁅s, x⁆ * d x * x +
          d x * s * ⁅d x, x⁆ * x) := by noncomm_ring [Ring.lie_def]
    rw [hid]
    exact T.sub_mem (lem29_l3 d hchar h hx (I.mul_mem_left (y * d x) s hs))
      (T.mul_mem_left (d x * y) _ (lem29_l3 d hchar h hx hs))
  have hid : d x * y * ⁅d x, x⁆ * x * t * d x * x =
      (⁅d x, x⁆ * y * d x * x + d x * ⁅y, x⁆ * d x * x + d x * y * ⁅d x, x⁆ * x) * (t * d x * x) -
      ((⁅d x, x⁆ * y * d x + d x * ⁅y, x⁆ * d x + d x * y * ⁅d x, x⁆) * (x * t) * d x * x -
        d x * y * ⁅d x, x⁆ * (x * t) * d x * x) := by noncomm_ring
  rw [hid]
  exact T.sub_mem (T.mul_mem_right _ (t * d x * x) (lem29_l3 d hchar h hx hy))
    (hq (x * t) (I.mul_mem_left x t ht))

/-- If $T$ is a semiprime two-sided ideal of a possibly non-unital associative ring $R$ such that
$R / T$ is $2$-torsion-free, and a derivation $d : R \to R$ satisfies
$\lbrack d(d(x)), x \rbrack x \in T$ for every element $x$ of a two-sided ideal $I$, then $d$ is
$T$-commuting on $I$. -/
theorem isIdealCommutingOn_of_forall_lie_apply_apply_mul_mem (I T : TwoSidedIdeal R)
    [T.IsSemiprime] (d : RingDerivation R) (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d (d x), x⁆ * x ∈ T) :
    Ring.IsIdealCommutingOn d T I := by
  refine isIdealCommutingOn_of_forall_lie_mul_mem I T d hchar fun x hx ↦ ?_
  have hbI : ⁅d x, x⁆ * x ∈ I := I.mul_mem_right ⁅d x, x⁆ x (lie_mem_right (d x) hx)
  have hstepB : ∀ y ∈ I, ∀ t ∈ I, (⁅d x, x⁆ * x) * y * (⁅d x, x⁆ * x) * t * d x * x ∈ T :=
    fun y hy t ht ↦ by
      have hxy := I.mul_mem_left x y hy
      have hid : (⁅d x, x⁆ * x) * y * (⁅d x, x⁆ * x) * t * d x * x =
          d x * (x * (x * y)) * ⁅d x, x⁆ * x * t * d x * x -
          x * (d x * (x * y) * ⁅d x, x⁆ * x * t * d x * x) := by noncomm_ring [Ring.lie_def]
      rw [hid]
      exact T.sub_mem (lem29_step4 d hchar h hx (I.mul_mem_left x (x * y) hxy) ht)
        (T.mul_mem_left x _ (lem29_step4 d hchar h hx hxy ht))
  refine mem_of_triple_sandwiched hbI fun y hy t ht ↦ ?_
  have hid : (⁅d x, x⁆ * x) * y * (⁅d x, x⁆ * x) * t * (⁅d x, x⁆ * x) =
      ((⁅d x, x⁆ * x) * y * (⁅d x, x⁆ * x) * t * d x * x) * x -
      ((⁅d x, x⁆ * x) * y * (⁅d x, x⁆ * x) * (t * x) * d x * x) := by noncomm_ring [Ring.lie_def]
  rw [hid]
  exact T.sub_mem (T.mul_mem_right _ x (hstepB y hy t ht))
    (hstepB y hy (t * x) (I.mul_mem_right t x ht))

/-- Elementwise $2$-torsion-free formulation of
`Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_apply_apply_mul_mem`: if
$(2 : \mathbb{N}) \bullet x \in T$ implies $x \in T$ for all $x \in R$, and
$\lbrack d(d(x)), x \rbrack x \in T$ for all $x \in I$, then $d$ is $T$-commuting on $I$. -/
theorem isIdealCommutingOn_of_forall_lie_apply_apply_mul_mem' (I T : TwoSidedIdeal R)
    [T.IsSemiprime] (d : RingDerivation R) (hchar : ∀ x : R, (2 : ℕ) • x ∈ T → x ∈ T)
    (h : ∀ x ∈ I, ⁅d (d x), x⁆ * x ∈ T) :
    Ring.IsIdealCommutingOn d T I :=
  isIdealCommutingOn_of_forall_lie_apply_apply_mul_mem I T d (quotient_two_torsion_free hchar) h

/-! ### 3. Semiprime-ideal Cheng theorem: $\lbrack d(x), x \rbrack d(x) \in T$ -/

private lemma thm210_eq_4 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d x, x⁆ * d x ∈ T) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    ⁅d x, x⁆ * d y + ⁅d x, y⁆ * d x + ⁅d y, x⁆ * d x ∈ T :=
  polarize_cubic hchar (fun z ↦ ⁅d z, z⁆ * d z) h hx hy
    (by noncomm_ring [Ring.lie_def, map_add, map_neg])

private lemma thm210_eq_6 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d x, x⁆ * d x ∈ T) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    ⁅d x, x⁆ * y * d x + ⁅d x, y⁆ * ⁅x, d x⁆ + ⁅d y, x⁆ * ⁅x, d x⁆ + ⁅y, x⁆ * d x * d x ∈ T := by
  have hid : ⁅d x, x⁆ * y * d x + ⁅d x, y⁆ * ⁅x, d x⁆ + ⁅d y, x⁆ * ⁅x, d x⁆ +
      ⁅y, x⁆ * d x * d x =
      (⁅d x, x⁆ * d (y * x) + ⁅d x, y * x⁆ * d x + ⁅d (y * x), x⁆ * d x) -
      (⁅d x, x⁆ * d y + ⁅d x, y⁆ * d x + ⁅d y, x⁆ * d x) * x -
      (2 : ℕ) • (y * (⁅d x, x⁆ * d x)) := by noncomm_ring [Ring.lie_def, d.leibniz]
  rw [hid]
  exact T.sub_mem (T.sub_mem (thm210_eq_4 d hchar h hx (I.mul_mem_left y x hx))
    (T.mul_mem_right _ x (thm210_eq_4 d hchar h hx hy)))
    (T.nsmul_mem 2 (T.mul_mem_left y _ (h x hx)))

private lemma thm210_eq_8 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d x, x⁆ * d x ∈ T) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    ⁅d x, y⁆ * d x * ⁅x, d x⁆ + ⁅d y, x⁆ * d x * ⁅x, d x⁆ + d y * ⁅d x, x⁆ * ⁅x, d x⁆ +
      y * ⁅d (d x), x⁆ * ⁅x, d x⁆ + ⁅y, x⁆ * d (d x) * ⁅x, d x⁆ ∈ T := by
  have hid : ⁅d x, y⁆ * d x * ⁅x, d x⁆ + ⁅d y, x⁆ * d x * ⁅x, d x⁆ +
      d y * ⁅d x, x⁆ * ⁅x, d x⁆ + y * ⁅d (d x), x⁆ * ⁅x, d x⁆ +
      ⁅y, x⁆ * d (d x) * ⁅x, d x⁆ =
      (⁅d x, x⁆ * (y * d x) * d x + ⁅d x, y * d x⁆ * ⁅x, d x⁆ +
        ⁅d (y * d x), x⁆ * ⁅x, d x⁆ + ⁅y * d x, x⁆ * d x * d x) -
      (⁅d x, x⁆ * y * d x + ⁅d x, y⁆ * ⁅x, d x⁆ + ⁅d y, x⁆ * ⁅x, d x⁆ +
        ⁅y, x⁆ * d x * d x) * d x -
      y * (⁅d x, x⁆ * d x) * d x - (⁅d x, y⁆ + ⁅d y, x⁆) * (⁅d x, x⁆ * d x) := by
    noncomm_ring [Ring.lie_def, d.leibniz]
  rw [hid]
  exact T.sub_mem (T.sub_mem (T.sub_mem
    (thm210_eq_6 d hchar h hx (I.mul_mem_right y (d x) hy))
    (T.mul_mem_right _ (d x) (thm210_eq_6 d hchar h hx hy)))
    (T.mul_mem_right _ (d x) (T.mul_mem_left y _ (h x hx))))
    (T.mul_mem_left (⁅d x, y⁆ + ⁅d y, x⁆) _ (h x hx))

private lemma thm210_eq_9 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d x, x⁆ * d x ∈ T) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    (2 : ℕ) • (⁅d x, x⁆ * y * d x * ⁅x, d x⁆) + d x * ⁅y, x⁆ * d x * ⁅x, d x⁆ +
      d x * y * ⁅d x, x⁆ * x * d x ∈ T := by
  have hid : (2 : ℕ) • (⁅d x, x⁆ * y * d x * ⁅x, d x⁆) + d x * ⁅y, x⁆ * d x * ⁅x, d x⁆ +
      d x * y * ⁅d x, x⁆ * x * d x =
      (⁅d x, x * y⁆ * d x * ⁅x, d x⁆ + ⁅d (x * y), x⁆ * d x * ⁅x, d x⁆ +
        d (x * y) * ⁅d x, x⁆ * ⁅x, d x⁆ + (x * y) * ⁅d (d x), x⁆ * ⁅x, d x⁆ +
        ⁅x * y, x⁆ * d (d x) * ⁅x, d x⁆) -
      x * (⁅d x, y⁆ * d x * ⁅x, d x⁆ + ⁅d y, x⁆ * d x * ⁅x, d x⁆ +
        d y * ⁅d x, x⁆ * ⁅x, d x⁆ + y * ⁅d (d x), x⁆ * ⁅x, d x⁆ +
        ⁅y, x⁆ * d (d x) * ⁅x, d x⁆) +
      (d x * y) * (⁅d x, x⁆ * d x) * x := by noncomm_ring [Ring.lie_def, d.leibniz]
  rw [hid]
  exact T.add_mem (T.sub_mem (thm210_eq_8 d hchar h hx (I.mul_mem_left x y hy))
    (T.mul_mem_left x _ (thm210_eq_8 d hchar h hx hy)))
    (T.mul_mem_right _ x (T.mul_mem_left (d x * y) _ (h x hx)))

private lemma thm210_eq_10 {I T : TwoSidedIdeal R} [hT : T.IsSemiprime] (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d x, x⁆ * d x ∈ T) {x : R} (hx : x ∈ I) :
    d x * ⁅d x, x⁆ ∈ T := by
  have hbI : d x * ⁅d x, x⁆ ∈ I := I.mul_mem_left (d x) ⁅d x, x⁆ (lie_mem_right (d x) hx)
  refine hT.mem_of_forall_mem_mul_mul_mem hbI fun y hy ↦ ?_
  have hid : (d x * ⁅d x, x⁆) * y * (d x * ⁅d x, x⁆) =
      ((2 : ℕ) • (⁅d x, x⁆ * (d x * y) * d x * ⁅x, d x⁆) +
        d x * ⁅d x * y, x⁆ * d x * ⁅x, d x⁆ + d x * (d x * y) * ⁅d x, x⁆ * x * d x) -
      d x * ((2 : ℕ) • (⁅d x, x⁆ * y * d x * ⁅x, d x⁆) + d x * ⁅y, x⁆ * d x * ⁅x, d x⁆ +
        d x * y * ⁅d x, x⁆ * x * d x) -
      (2 : ℕ) • ((⁅d x, x⁆ * d x) * (y * d x * ⁅x, d x⁆)) := by noncomm_ring [Ring.lie_def]
  rw [hid]
  exact T.sub_mem (T.sub_mem (thm210_eq_9 d hchar h hx (I.mul_mem_left (d x) y hy))
    (T.mul_mem_left (d x) _ (thm210_eq_9 d hchar h hx hy)))
    (T.nsmul_mem 2 (T.mul_mem_right _ (y * d x * ⁅x, d x⁆) (h x hx)))

private lemma thm210_claims_ab {I T : TwoSidedIdeal R} [hT : T.IsSemiprime] (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d x, x⁆ * d x ∈ T) {x : R} (hx : x ∈ I) :
    ⁅d x, x⁆ * ⁅d x, x⁆ ∈ T ∧ ⁅⁅d x, x⁆, x⁆ * d x ∈ T := by
  have h10 : d x * ⁅d x, x⁆ ∈ T := thm210_eq_10 d hchar h hx
  have hmid : ⁅d x, x⁆ * x * d x ∈ T := by
    have hcI : ⁅d x, x⁆ * x * d x ∈ I :=
      I.mul_mem_right (⁅d x, x⁆ * x) (d x) (I.mul_mem_right ⁅d x, x⁆ x (lie_mem_right (d x) hx))
    refine hT.mem_of_forall_mem_mul_mul_mem hcI fun y hy ↦ ?_
    have hid : (⁅d x, x⁆ * x * d x) * y * (⁅d x, x⁆ * x * d x) =
        (⁅d x, x⁆ * x) * (((2 : ℕ) • (⁅d x, x⁆ * y * d x * ⁅x, d x⁆) +
          d x * ⁅y, x⁆ * d x * ⁅x, d x⁆ + d x * y * ⁅d x, x⁆ * x * d x) +
          (2 : ℕ) • ((⁅d x, x⁆ * y) * (d x * ⁅d x, x⁆)) +
          (d x * ⁅y, x⁆) * (d x * ⁅d x, x⁆)) := by noncomm_ring [Ring.lie_def]
    rw [hid]
    exact T.mul_mem_left (⁅d x, x⁆ * x) _
      (T.add_mem (T.add_mem (thm210_eq_9 d hchar h hx hy)
        (T.nsmul_mem 2 (T.mul_mem_left (⁅d x, x⁆ * y) _ h10)))
        (T.mul_mem_left (d x * ⁅y, x⁆) _ h10))
  refine ⟨?_, ?_⟩
  · have hid : ⁅d x, x⁆ * ⁅d x, x⁆ = (⁅d x, x⁆ * d x) * x - (⁅d x, x⁆ * x * d x) := by
      noncomm_ring [Ring.lie_def]
    rw [hid]; exact T.sub_mem (T.mul_mem_right _ x (h x hx)) hmid
  · have hid : ⁅⁅d x, x⁆, x⁆ * d x = (⁅d x, x⁆ * x * d x) - x * (⁅d x, x⁆ * d x) := by
      noncomm_ring [Ring.lie_def]
    rw [hid]; exact T.sub_mem hmid (T.mul_mem_left x _ (h x hx))

private lemma thm210_eq_16 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d x, x⁆ * d x ∈ T) {x y z : R} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    ⁅⁅d x, x⁆, y⁆ * d z + (⁅d x, y⁆ + ⁅d y, x⁆) * ⁅z, d x⁆ + d y * ⁅z, x⁆ * d x +
      ⁅y, x⁆ * d z * d x ∈ T := by
  have hid : ⁅⁅d x, x⁆, y⁆ * d z + (⁅d x, y⁆ + ⁅d y, x⁆) * ⁅z, d x⁆ + d y * ⁅z, x⁆ * d x +
      ⁅y, x⁆ * d z * d x =
      (⁅d x, x⁆ * d (y * z) + ⁅d x, y * z⁆ * d x + ⁅d (y * z), x⁆ * d x) -
      (⁅d x, x⁆ * d y + ⁅d x, y⁆ * d x + ⁅d y, x⁆ * d x) * z -
      y * (⁅d x, x⁆ * d z + ⁅d x, z⁆ * d x + ⁅d z, x⁆ * d x) := by
    noncomm_ring [Ring.lie_def, d.leibniz]
  rw [hid]
  exact T.sub_mem (T.sub_mem (thm210_eq_4 d hchar h hx (I.mul_mem_left y z hz))
    (T.mul_mem_right _ z (thm210_eq_4 d hchar h hx hy)))
    (T.mul_mem_left y _ (thm210_eq_4 d hchar h hx hz))

private lemma thm210_eq_18 {I T : TwoSidedIdeal R} [hT : T.IsSemiprime] (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d x, x⁆ * d x ∈ T) {x t : R} (hx : x ∈ I) (ht : t ∈ I) :
    ⁅⁅d x, x⁆, x⁆ * t * d (d x) ∈ T := by
  have h17 : ∀ y ∈ I, ∀ z ∈ I,
      ⁅⁅d x, x⁆, y⁆ * z * d (d x) + ⁅y, x⁆ * z * d (d x) * d x ∈ T := fun y hy z hz ↦ by
    have hid : ⁅⁅d x, x⁆, y⁆ * z * d (d x) + ⁅y, x⁆ * z * d (d x) * d x =
        (⁅⁅d x, x⁆, y⁆ * d (z * d x) + (⁅d x, y⁆ + ⁅d y, x⁆) * ⁅z * d x, d x⁆ +
          d y * ⁅z * d x, x⁆ * d x + ⁅y, x⁆ * d (z * d x) * d x) -
        (⁅⁅d x, x⁆, y⁆ * d z + (⁅d x, y⁆ + ⁅d y, x⁆) * ⁅z, d x⁆ + d y * ⁅z, x⁆ * d x +
          ⁅y, x⁆ * d z * d x) * d x -
        (d y * z) * (⁅d x, x⁆ * d x) := by noncomm_ring [Ring.lie_def, d.leibniz]
    rw [hid]
    exact T.sub_mem (T.sub_mem (thm210_eq_16 d hchar h hx hy (I.mul_mem_right z (d x) hz))
      (T.mul_mem_right _ (d x) (thm210_eq_16 d hchar h hx hy hz)))
      (T.mul_mem_left (d y * z) _ (h x hx))
  have hbI : ⁅⁅d x, x⁆, x⁆ * t * d (d x) ∈ I :=
    I.mul_mem_right _ (d (d x)) (I.mul_mem_left ⁅⁅d x, x⁆, x⁆ t ht)
  refine hT.mem_of_forall_mem_mul_mul_mem hbI fun w _ ↦ ?_
  have hzI : d (d x) * w * ⁅⁅d x, x⁆, x⁆ * t ∈ I :=
    I.mul_mem_left (d (d x) * w * ⁅⁅d x, x⁆, x⁆) t ht
  have hid : (⁅⁅d x, x⁆, x⁆ * t * d (d x)) * w * (⁅⁅d x, x⁆, x⁆ * t * d (d x)) =
      (⁅⁅d x, x⁆, x * t⁆ * (d (d x) * w * ⁅⁅d x, x⁆, x⁆ * t) * d (d x) +
        ⁅x * t, x⁆ * (d (d x) * w * ⁅⁅d x, x⁆, x⁆ * t) * d (d x) * d x) -
      x * (⁅⁅d x, x⁆, t⁆ * (d (d x) * w * ⁅⁅d x, x⁆, x⁆ * t) * d (d x) +
        ⁅t, x⁆ * (d (d x) * w * ⁅⁅d x, x⁆, x⁆ * t) * d (d x) * d x) := by
    noncomm_ring [Ring.lie_def]
  rw [hid]
  exact T.sub_mem (h17 (x * t) (I.mul_mem_left x t ht) _ hzI)
    (T.mul_mem_left x _ (h17 t ht _ hzI))

private lemma thm210_eq_21 {I T : TwoSidedIdeal R} [T.IsSemiprime] (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d x, x⁆ * d x ∈ T) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    ⁅⁅d x, x⁆, y⁆ * ⁅x, d x⁆ + (⁅d x, y⁆ + ⁅d y, x⁆) * ⁅x, ⁅x, d x⁆⁆ ∈ T := by
  have h10 := thm210_eq_10 d hchar h hx
  obtain ⟨hA, hB⟩ := thm210_claims_ab d hchar h hx
  have hid : ⁅⁅d x, x⁆, y⁆ * ⁅x, d x⁆ + (⁅d x, y⁆ + ⁅d y, x⁆) * ⁅x, ⁅x, d x⁆⁆ =
      (⁅⁅d x, x⁆, y * x⁆ * d x + (⁅d x, y * x⁆ + ⁅d (y * x), x⁆) * ⁅x, d x⁆ +
        d (y * x) * ⁅x, x⁆ * d x + ⁅y * x, x⁆ * d x * d x) -
      (⁅⁅d x, x⁆, y⁆ * d x + (⁅d x, y⁆ + ⁅d y, x⁆) * ⁅x, d x⁆ +
        d y * ⁅x, x⁆ * d x + ⁅y, x⁆ * d x * d x) * x -
      y * (⁅⁅d x, x⁆, x⁆ * d x) + (2 : ℕ) • (y * (⁅d x, x⁆ * ⁅d x, x⁆)) +
      (2 : ℕ) • (⁅y, x⁆ * (d x * ⁅d x, x⁆)) + ⁅y, x⁆ * (⁅d x, x⁆ * d x) := by
    noncomm_ring [Ring.lie_def, d.leibniz]
  rw [hid]
  exact T.add_mem (T.add_mem (T.add_mem
    (T.sub_mem (T.sub_mem (thm210_eq_16 d hchar h hx (I.mul_mem_left y x hx) hx)
      (T.mul_mem_right _ x (thm210_eq_16 d hchar h hx hy hx))) (T.mul_mem_left y _ hB))
    (T.nsmul_mem 2 (T.mul_mem_left y _ hA)))
    (T.nsmul_mem 2 (T.mul_mem_left ⁅y, x⁆ _ h10)))
    (T.mul_mem_left ⁅y, x⁆ _ (h x hx))

private lemma thm210_eq_23 {I T : TwoSidedIdeal R} [T.IsSemiprime] (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d x, x⁆ * d x ∈ T) {x t : R} (hx : x ∈ I) (ht : t ∈ I) :
    ⁅x, d x⁆ * t * d (d x) ∈ T := by
  let a : R := ⁅d x, x⁆
  have hA : a * a ∈ T := (thm210_claims_ab d hchar h hx).1
  have h22 : ∀ y ∈ I, ⁅a, y⁆ * ⁅x, d x⁆ * t * d (d x) ∈ T := fun y hy ↦ by
    have hid : ⁅a, y⁆ * ⁅x, d x⁆ * t * d (d x) =
        (⁅a, y⁆ * ⁅x, d x⁆ + (⁅d x, y⁆ + ⁅d y, x⁆) * ⁅x, ⁅x, d x⁆⁆) * (t * d (d x)) -
        (⁅d x, y⁆ + ⁅d y, x⁆) * (⁅a, x⁆ * t * d (d x)) := by noncomm_ring [a, Ring.lie_def]
    rw [hid]
    exact T.sub_mem (T.mul_mem_right _ (t * d (d x)) (thm210_eq_21 d hchar h hx hy))
      (T.mul_mem_left (⁅d x, y⁆ + ⁅d y, x⁆) _ (thm210_eq_18 d hchar h hx ht))
  have hbI : a * t * d (d x) ∈ I := I.mul_mem_right (a * t) (d (d x)) (I.mul_mem_left a t ht)
  have hbT : a * t * d (d x) ∈ T := mem_of_triple_sandwiched hbI fun u₁ _ u₂ hu₂ ↦ by
    let v : R := t * d (d x) * u₁
    let y : R := t * d (d x) * u₂
    have hyI : y ∈ I := I.mul_mem_left (t * d (d x)) u₂ hu₂
    have hid : (a * t * d (d x)) * u₁ * (a * t * d (d x)) * u₂ * (a * t * d (d x)) =
        (⁅a, (a * v) * y⁆ * ⁅x, d x⁆ * t * d (d x) -
          (a * v) * (⁅a, y⁆ * ⁅x, d x⁆ * t * d (d x))) +
        (a * a) * (v * y * a * t * d (d x)) := by noncomm_ring [a, v, y, Ring.lie_def]
    rw [hid]
    exact T.add_mem (T.sub_mem (h22 ((a * v) * y) (I.mul_mem_left (a * v) y hyI))
      (T.mul_mem_left (a * v) _ (h22 y hyI))) (T.mul_mem_right _ (v * y * a * t * d (d x)) hA)
  have hid : ⁅x, d x⁆ * t * d (d x) = -(a * t * d (d x)) := by noncomm_ring [a, Ring.lie_def]
  rw [hid]; exact T.neg_mem hbT

private lemma thm210_eq_25 {I T : TwoSidedIdeal R} [T.IsSemiprime] (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d x, x⁆ * d x ∈ T) {x y u t : R}
    (hx : x ∈ I) (hy : y ∈ I) (hu : u ∈ I) (ht : t ∈ I) :
    (⁅y, d x⁆ + ⁅x, d y⁆) * u * d (d x) * t * d (d x) ∈ T := by
  have h24 : ∀ s ∈ I, (⁅y, d x⁆ + ⁅x, d y⁆) * s * d (d x) + ⁅x, d x⁆ * s * d (d y) ∈ T :=
    fun s hs ↦ polarize_cubic hchar (fun z ↦ ⁅z, d z⁆ * s * d (d z))
      (fun z hz ↦ thm210_eq_23 d hchar h hz hs) hx hy
      (by noncomm_ring [Ring.lie_def, map_add, map_neg])
  have hid : (⁅y, d x⁆ + ⁅x, d y⁆) * u * d (d x) * t * d (d x) =
      ((⁅y, d x⁆ + ⁅x, d y⁆) * (u * d (d x) * t) * d (d x) +
        ⁅x, d x⁆ * (u * d (d x) * t) * d (d y)) -
      (⁅x, d x⁆ * u * d (d x)) * (t * d (d y)) := by noncomm_ring
  rw [hid]
  exact T.sub_mem (h24 (u * d (d x) * t) (I.mul_mem_left (u * d (d x)) t ht))
    (T.mul_mem_right _ (t * d (d y)) (thm210_eq_23 d hchar h hx hu))

/-- **Semiprime-ideal Cheng commuting derivation theorem**: if $T$ is a semiprime two-sided ideal
of a possibly non-unital associative ring $R$ such that $R / T$ is $2$-torsion-free, and a
derivation $d : R \to R$ satisfies $\lbrack d(x), x \rbrack d(x) \in T$ for every element $x$ of a
two-sided ideal $I$, then $d$ is $T$-commuting on $I$. -/
theorem isIdealCommutingOn_of_forall_lie_mul_apply_mem (I T : TwoSidedIdeal R) [hT : T.IsSemiprime]
    (d : RingDerivation R) (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅d x, x⁆ * d x ∈ T) :
    Ring.IsIdealCommutingOn d T I := by
  refine isIdealCommutingOn_of_forall_lie_apply_apply_mul_mem I T d hchar fun x hx ↦ ?_
  let c : R := ⁅d (d x), x⁆ * x
  have hcI : c ∈ I := I.mul_mem_right ⁅d (d x), x⁆ x (lie_mem_right (d (d x)) hx)
  have hcud : ∀ u ∈ I, c * u * d (d x) ∈ T := fun u hu ↦ by
    have hqI : c * u * d (d x) ∈ I := I.mul_mem_right (c * u) (d (d x)) (I.mul_mem_left c u hu)
    refine hT.mem_of_forall_mem_mul_mul_mem hqI fun w _ ↦ ?_
    let t : R := w * c * u
    have htI : t ∈ I := I.mul_mem_left (w * c) u hu
    have hid : (c * u * d (d x)) * w * (c * u * d (d x)) =
        -(((⁅d x * x, d x⁆ + ⁅x, d (d x * x)⁆) * u * d (d x) * t * d (d x)) +
          (⁅d x, x⁆ * d x) * (u * d (d x) * t * d (d x)) +
          (2 : ℕ) • ((d x * ⁅d x, x⁆) * (u * d (d x) * t * d (d x)))) := by
      noncomm_ring [c, t, Ring.lie_def, d.leibniz]
    rw [hid]
    exact T.neg_mem (T.add_mem (T.add_mem
      (thm210_eq_25 d hchar h hx (I.mul_mem_left (d x) x hx) hu htI)
      (T.mul_mem_right _ (u * d (d x) * t * d (d x)) (h x hx)))
      (T.nsmul_mem 2 (T.mul_mem_right _ (u * d (d x) * t * d (d x))
        (thm210_eq_10 d hchar h hx))))
  refine hT.mem_of_forall_mem_mul_mul_mem hcI fun u hu ↦ ?_
  have hid : c * u * c = ((c * u * d (d x)) * x - c * (u * x) * d (d x)) * x := by
    noncomm_ring [c, Ring.lie_def]
  rw [hid]
  exact T.mul_mem_right _ x
    (T.sub_mem (T.mul_mem_right _ x (hcud u hu)) (hcud (u * x) (I.mul_mem_right u x hu)))

/-- Elementwise $2$-torsion-free formulation of
`Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_mul_apply_mem`: if
$(2 : \mathbb{N}) \bullet x \in T$ implies $x \in T$ for all $x \in R$, and
$\lbrack d(x), x \rbrack d(x) \in T$ for all $x \in I$, then $d$ is $T$-commuting on $I$. -/
theorem isIdealCommutingOn_of_forall_lie_mul_apply_mem' (I T : TwoSidedIdeal R) [T.IsSemiprime]
    (d : RingDerivation R) (hchar : ∀ x : R, (2 : ℕ) • x ∈ T → x ∈ T)
    (h : ∀ x ∈ I, ⁅d x, x⁆ * d x ∈ T) :
    Ring.IsIdealCommutingOn d T I :=
  isIdealCommutingOn_of_forall_lie_mul_apply_mem I T d (quotient_two_torsion_free hchar) h

/-! ### 4. Opposite-ring dual theorem: $d(x) \lbrack d(x), x \rbrack \in T$ -/

private lemma isSemiprime_op {T : TwoSidedIdeal R} (hT : T.IsSemiprime) : T.op.IsSemiprime := by
  refine TwoSidedIdeal.isSemiprime_iff.mpr fun J hJ ↦ ?_
  have hJu : J.unop * J.unop ≤ T := by
    rw [← TwoSidedIdeal.unop_mul]
    exact fun x hx ↦ TwoSidedIdeal.mem_op_iff.mp (hJ (TwoSidedIdeal.mem_unop_iff.mp hx))
  exact fun y hy ↦ TwoSidedIdeal.mem_op_iff.mpr
    (hT.le_of_mul_self_le hJu (TwoSidedIdeal.mem_unop_iff.mpr hy))

/-- If $T$ is a semiprime two-sided ideal of a possibly non-unital associative ring $R$ such that
$R / T$ is $2$-torsion-free, and a derivation $d : R \to R$ satisfies
$d(x) \lbrack d(x), x \rbrack \in T$ for every element $x$ of a two-sided ideal $I$, then $d$ is
$T$-commuting on $I$. -/
theorem isIdealCommutingOn_of_forall_apply_mul_lie_mem (I T : TwoSidedIdeal R) [hT : T.IsSemiprime]
    (d : RingDerivation R) (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, d x * ⁅d x, x⁆ ∈ T) :
    Ring.IsIdealCommutingOn d T I := by
  have : T.op.IsSemiprime := isSemiprime_op hT
  have hop : Ring.IsIdealCommutingOn (mulOppositeEquiv d) T.op (I.op : Set Rᵐᵒᵖ) := by
    refine isIdealCommutingOn_of_forall_lie_mul_apply_mem' I.op T.op (mulOppositeEquiv d)
      (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · rw [TwoSidedIdeal.mem_op_iff, two_nsmul, MulOpposite.unop_add, ← two_nsmul] at hy
      exact TwoSidedIdeal.mem_op_iff.mpr (mem_of_two_nsmul_mem hchar hy)
    · rw [TwoSidedIdeal.mem_op_iff] at hy ⊢
      simp only [mulOppositeEquiv_apply, Ring.lie_def, MulOpposite.unop_mul, MulOpposite.unop_sub,
        MulOpposite.unop_op]
      have hid : d y.unop * (y.unop * d y.unop - d y.unop * y.unop) =
          -(d y.unop * ⁅d y.unop, y.unop⁆) := by noncomm_ring [Ring.lie_def]
      rw [hid]; exact T.neg_mem (h y.unop hy)
  have hpre : (MulOpposite.unop ⁻¹' (I : Set R)) = (I.op : Set Rᵐᵒᵖ) := by
    ext y; exact TwoSidedIdeal.mem_op_iff.symm
  have hop' : Ring.IsIdealCommutingOn (fun y : Rᵐᵒᵖ ↦ MulOpposite.op (d y.unop))
      T.op (MulOpposite.unop ⁻¹' (I : Set R)) := by
    rw [hpre]
    simpa only [Ring.isIdealCommutingOn_iff, mulOppositeEquiv_apply] using hop
  exact Ring.isIdealCommutingOn_op_iff.mp hop'

/-- Elementwise $2$-torsion-free formulation of
`Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_apply_mul_lie_mem`: if
$(2 : \mathbb{N}) \bullet x \in T$ implies $x \in T$ for all $x \in R$, and
$d(x) \lbrack d(x), x \rbrack \in T$ for all $x \in I$, then $d$ is $T$-commuting on $I$. -/
theorem isIdealCommutingOn_of_forall_apply_mul_lie_mem' (I T : TwoSidedIdeal R) [T.IsSemiprime]
    (d : RingDerivation R) (hchar : ∀ x : R, (2 : ℕ) • x ∈ T → x ∈ T)
    (h : ∀ x ∈ I, d x * ⁅d x, x⁆ ∈ T) :
    Ring.IsIdealCommutingOn d T I :=
  isIdealCommutingOn_of_forall_apply_mul_lie_mem I T d (quotient_two_torsion_free hchar) h

end SemiprimeIdealIdentities

end Papers.arxiv_2502_17965
