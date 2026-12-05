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

public import PaperLib.RingTheory.Derivation.RingDerivation.Posner

import Mathlib.Tactic.NoncommRing

/-!
# Semiprime-Ideal Commuting Derivations Under Nested Engel Identities

This module formalizes the semiprime-ideal generalization of Vukman's commuting derivation theorem
from Section 2 of Sandhu and Rehman (`arXiv:2502.17965`, 2025-11-26), using the canonical
$T$-commuting predicate `Ring.IsIdealCommutingOn` from
`PaperLib.RingTheory.Derivation.RingDerivation.Basic`.

Given an associative (possibly non-unital) ring $R$, a derivation $d : R \to R$, a two-sided ideal
$T$ of $R$, and a subset $K \subseteq R$, $d$ is *$T$-commuting on $K$*
(`Ring.IsIdealCommutingOn d T K`) if $\lbrack d(x), x \rbrack \in T$ for all $x \in K$.
When $T$ is a semiprime two-sided ideal such that $R / T$ has no nonzero $2$-torsion and $I$ is any
two-sided ideal of $R$ satisfying $\lbrack \lbrack d(x), x \rbrack, x \rbrack \in T$ for all
$x \in I$, we prove that $d$ is $T$-commuting on $I$ without assuming $d(I) \subseteq I$.

## Main declarations

- `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_lie_mem`: semiprime-ideal Vukman
  theorem deducing `Ring.IsIdealCommutingOn d T I` from
  $\lbrack \lbrack d(x), x \rbrack, x \rbrack \in T$ on $I$ and $2$-torsion-freeness of $R / T$.
- `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_lie_mem'`: elementwise
  $2$-torsion-free variant phrased directly via $(2 : \mathbb{N}) \bullet x \in T \implies x \in T$.

## Source correspondence

- `arXiv:2502.17965`, Abstract and Section 1 (`arXiv.tex`, lines 52, 59):
  covered via `Ring.IsIdealCommutingOn`, `Ring.isIdealCommutingOn_def`,
  `Ring.isIdealCommutingOn_iff`, and `Ring.isIdealCommutingOn_bot_iff` in
  `PaperLib.RingTheory.Derivation.RingDerivation.Basic`.
- `arXiv:2502.17965`, `\label{thm-01}` (`arXiv.tex`, lines 73--191):
  `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_lie_mem`,
  `Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_lie_mem'`.

## Formalization Notes

- **Formalization note on $\mathrm{char}(R / T) \neq 2$ and ideal side conditions in
  `\label{thm-01}`**: For a semiprime quotient ring $R / T$ (which need not be prime, e.g.,
  $\mathbb{Z} \times \mathbb{Z} / 2\mathbb{Z}$ of additive exponent $0$ with nonzero $2$-torsion),
  the proof invokes $\mathrm{char}(R / T) \neq 2$ at `arXiv.tex` lines 90--95 and 183--188 to
  cancel multiplication by $2$ modulo $T$. Following standard convention in semiprime ring theory,
  this hypothesis is formalized as $2$-torsion-freeness of $R / T$. In addition, the assumptions
  $I \neq \{0\}$ and $T \subsetneq I$ in `\label{thm-01}` are not used in the proof and are omitted
  so the theorem applies to arbitrary two-sided ideals $I$ of possibly non-unital rings.
-/

public section

namespace Papers.arxiv_2502_17965

open RingDerivation

/-! ### Semiprime-ideal Vukman commuting derivation theorem -/

section VukmanTheorem

variable {R : Type*} [NonUnitalRing R]

private lemma lie_mem_left {I : TwoSidedIdeal R} {x : R} (hx : x ∈ I) (r : R) :
    ⁅x, r⁆ ∈ I := by
  rw [Ring.lie_def]
  exact I.sub_mem (I.mul_mem_right x r hx) (I.mul_mem_left r x hx)

private lemma lie_mem_right {I : TwoSidedIdeal R} (r : R) {x : R} (hx : x ∈ I) :
    ⁅r, x⁆ ∈ I := by
  rw [Ring.lie_def]
  exact I.sub_mem (I.mul_mem_left r x hx) (I.mul_mem_right x r hx)

private lemma mem_of_two_nsmul_mem {T : TwoSidedIdeal R}
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0) {a : R} (ha : (2 : ℕ) • a ∈ T) :
    a ∈ T := by
  rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem] at ha ⊢
  exact hchar _ (by rwa [← map_nsmul])

private lemma vukman_eq_3 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅⁅d x, x⁆, x⁆ ∈ T) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    ⁅⁅d x, x⁆, y⁆ + ⁅⁅d x, y⁆, x⁆ + ⁅⁅d y, x⁆, x⁆ ∈ T := by
  apply mem_of_two_nsmul_mem hchar
  have hxy : ⁅⁅d (x + y), x + y⁆, x + y⁆ ∈ T := h (x + y) (I.add_mem hx hy)
  have hnxy : ⁅⁅d (-x + y), -x + y⁆, -x + y⁆ ∈ T := h (-x + y) (I.add_mem (I.neg_mem hx) hy)
  have hyy : (2 : ℕ) • ⁅⁅d y, y⁆, y⁆ ∈ T := T.nsmul_mem 2 (h y hy)
  have hcomb : ⁅⁅d (x + y), x + y⁆, x + y⁆ + ⁅⁅d (-x + y), -x + y⁆, -x + y⁆ -
      (2 : ℕ) • ⁅⁅d y, y⁆, y⁆ ∈ T := T.sub_mem (T.add_mem hxy hnxy) hyy
  have hid : (2 : ℕ) • (⁅⁅d x, x⁆, y⁆ + ⁅⁅d x, y⁆, x⁆ + ⁅⁅d y, x⁆, x⁆) =
      ⁅⁅d (x + y), x + y⁆, x + y⁆ + ⁅⁅d (-x + y), -x + y⁆, -x + y⁆ -
        (2 : ℕ) • ⁅⁅d y, y⁆, y⁆ := by
    noncomm_ring [Ring.lie_def, map_add, map_neg]
  rwa [hid]

private lemma vukman_eq_4 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅⁅d x, x⁆, x⁆ ∈ T) {x y z : R} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    ⁅d x, y⁆ * ⁅z, x⁆ + ⁅y, x⁆ * ⁅d x, z⁆ + (2 : ℕ) • (⁅d y, x⁆ * ⁅z, x⁆) +
      d y * ⁅⁅z, x⁆, x⁆ + (2 : ℕ) • (⁅y, x⁆ * ⁅d z, x⁆) + ⁅⁅y, x⁆, x⁆ * d z ∈ T := by
  have hyz := vukman_eq_3 d hchar h hx (I.mul_mem_left y z hz)
  have hy_z := T.mul_mem_right _ z (vukman_eq_3 d hchar h hx hy)
  have h_yz := T.mul_mem_left y _ (vukman_eq_3 d hchar h hx hz)
  have hcomb := T.sub_mem (T.sub_mem hyz hy_z) h_yz
  have hid : ⁅d x, y⁆ * ⁅z, x⁆ + ⁅y, x⁆ * ⁅d x, z⁆ + (2 : ℕ) • (⁅d y, x⁆ * ⁅z, x⁆) +
      d y * ⁅⁅z, x⁆, x⁆ + (2 : ℕ) • (⁅y, x⁆ * ⁅d z, x⁆) + ⁅⁅y, x⁆, x⁆ * d z =
      (⁅⁅d x, x⁆, y * z⁆ + ⁅⁅d x, y * z⁆, x⁆ + ⁅⁅d (y * z), x⁆, x⁆) -
        (⁅⁅d x, x⁆, y⁆ + ⁅⁅d x, y⁆, x⁆ + ⁅⁅d y, x⁆, x⁆) * z -
        y * (⁅⁅d x, x⁆, z⁆ + ⁅⁅d x, z⁆, x⁆ + ⁅⁅d z, x⁆, x⁆) := by
    noncomm_ring [Ring.lie_def, d.leibniz]
  rwa [hid]

private lemma vukman_eq_5 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅⁅d x, x⁆, x⁆ ∈ T) {x y z : R} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    (3 : ℕ) • (⁅y, x⁆ * z * ⁅d x, x⁆) + (2 : ℕ) • (⁅y, x⁆ * ⁅z, x⁆ * d x) +
      ⁅⁅y, x⁆, x⁆ * z * d x ∈ T := by
  have hzx := vukman_eq_4 d hchar h hx hy (I.mul_mem_left z x hx)
  have hz_x := T.mul_mem_right _ x (vukman_eq_4 d hchar h hx hy hz)
  have hcomb := T.sub_mem hzx hz_x
  have hid : (3 : ℕ) • (⁅y, x⁆ * z * ⁅d x, x⁆) + (2 : ℕ) • (⁅y, x⁆ * ⁅z, x⁆ * d x) +
      ⁅⁅y, x⁆, x⁆ * z * d x =
      (⁅d x, y⁆ * ⁅z * x, x⁆ + ⁅y, x⁆ * ⁅d x, z * x⁆ + (2 : ℕ) • (⁅d y, x⁆ * ⁅z * x, x⁆) +
        d y * ⁅⁅z * x, x⁆, x⁆ + (2 : ℕ) • (⁅y, x⁆ * ⁅d (z * x), x⁆) +
        ⁅⁅y, x⁆, x⁆ * d (z * x)) -
      (⁅d x, y⁆ * ⁅z, x⁆ + ⁅y, x⁆ * ⁅d x, z⁆ + (2 : ℕ) • (⁅d y, x⁆ * ⁅z, x⁆) +
        d y * ⁅⁅z, x⁆, x⁆ + (2 : ℕ) • (⁅y, x⁆ * ⁅d z, x⁆) + ⁅⁅y, x⁆, x⁆ * d z) * x := by
    noncomm_ring [Ring.lie_def, d.leibniz]
  rwa [hid]

private lemma vukman_eq_8 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅⁅d x, x⁆, x⁆ ∈ T) {x y z : R} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    (2 : ℕ) • (⁅y, x⁆ * ⁅z, x⁆ * ⁅d x, x⁆) + ⁅⁅y, x⁆, x⁆ * z * ⁅d x, x⁆ ∈ T := by
  have h7 := T.mul_mem_right _ x (vukman_eq_5 d hchar h hx hy hz)
  have h6 := vukman_eq_5 d hchar h hx hy (I.mul_mem_left z x hx)
  have h0 := T.nsmul_mem 3 (T.mul_mem_left (⁅y, x⁆ * z) _ (h x hx))
  have hcomb := T.sub_mem (T.sub_mem h7 h6) h0
  have hid : (2 : ℕ) • (⁅y, x⁆ * ⁅z, x⁆ * ⁅d x, x⁆) + ⁅⁅y, x⁆, x⁆ * z * ⁅d x, x⁆ =
      ((3 : ℕ) • (⁅y, x⁆ * z * ⁅d x, x⁆) + (2 : ℕ) • (⁅y, x⁆ * ⁅z, x⁆ * d x) +
        ⁅⁅y, x⁆, x⁆ * z * d x) * x -
      ((3 : ℕ) • (⁅y, x⁆ * (z * x) * ⁅d x, x⁆) + (2 : ℕ) • (⁅y, x⁆ * ⁅z * x, x⁆ * d x) +
        ⁅⁅y, x⁆, x⁆ * (z * x) * d x) -
      (3 : ℕ) • ((⁅y, x⁆ * z) * ⁅⁅d x, x⁆, x⁆) := by
    noncomm_ring [Ring.lie_def]
  rwa [hid]

private lemma vukman_eq_8_1 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅⁅d x, x⁆, x⁆ ∈ T) {x y z : R} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    ⁅d x, x⁆ * y * ⁅z, x⁆ * ⁅d x, x⁆ + ⁅d x, x⁆ * ⁅y, x⁆ * z * ⁅d x, x⁆ ∈ T := by
  apply mem_of_two_nsmul_mem hchar
  have hdxy := vukman_eq_8 d hchar h hx (I.mul_mem_left (d x) y hy) hz
  have hdx_y := T.mul_mem_left (d x) _ (vukman_eq_8 d hchar h hx hy hz)
  have h0 := T.mul_mem_right _ (y * z * ⁅d x, x⁆) (h x hx)
  have hcomb := T.sub_mem (T.sub_mem hdxy hdx_y) h0
  have hid : (2 : ℕ) • (⁅d x, x⁆ * y * ⁅z, x⁆ * ⁅d x, x⁆ + ⁅d x, x⁆ * ⁅y, x⁆ * z * ⁅d x, x⁆) =
      ((2 : ℕ) • (⁅d x * y, x⁆ * ⁅z, x⁆ * ⁅d x, x⁆) + ⁅⁅d x * y, x⁆, x⁆ * z * ⁅d x, x⁆) -
      d x * ((2 : ℕ) • (⁅y, x⁆ * ⁅z, x⁆ * ⁅d x, x⁆) + ⁅⁅y, x⁆, x⁆ * z * ⁅d x, x⁆) -
      ⁅⁅d x, x⁆, x⁆ * (y * z * ⁅d x, x⁆) := by
    noncomm_ring [Ring.lie_def]
  rwa [hid]

private lemma vukman_eq_8_2 {I T : TwoSidedIdeal R} [hT : T.IsSemiprime] (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅⁅d x, x⁆, x⁆ ∈ T) {x t : R} (hx : x ∈ I) (ht : t ∈ I) :
    ⁅d x, x⁆ * ⁅t, x⁆ * ⁅d x, x⁆ ∈ T := by
  have haI : ⁅d x, x⁆ ∈ I := lie_mem_right (d x) hx
  have hprod : ∀ y ∈ I, ∀ z ∈ I, ⁅d x, x⁆ * y * z * ⁅d x, x⁆ * ⁅t, x⁆ * ⁅d x, x⁆ ∈ T := by
    intro y hy z hz
    have hzat := vukman_eq_8_1 d hchar h hx hy (I.mul_mem_left (z * ⁅d x, x⁆) t ht)
    have hz_ta := T.mul_mem_right _ (t * ⁅d x, x⁆) (vukman_eq_8_1 d hchar h hx hy hz)
    have h0 := T.mul_mem_right _ (t * ⁅d x, x⁆)
      (T.mul_mem_left (⁅d x, x⁆ * y * z) _ (h x hx))
    have hcomb := T.sub_mem (T.sub_mem hzat hz_ta) h0
    have hid : ⁅d x, x⁆ * y * z * ⁅d x, x⁆ * ⁅t, x⁆ * ⁅d x, x⁆ =
        (⁅d x, x⁆ * y * ⁅z * ⁅d x, x⁆ * t, x⁆ * ⁅d x, x⁆ +
          ⁅d x, x⁆ * ⁅y, x⁆ * (z * ⁅d x, x⁆ * t) * ⁅d x, x⁆) -
        (⁅d x, x⁆ * y * ⁅z, x⁆ * ⁅d x, x⁆ + ⁅d x, x⁆ * ⁅y, x⁆ * z * ⁅d x, x⁆) *
          (t * ⁅d x, x⁆) -
        (⁅d x, x⁆ * y * z) * ⁅⁅d x, x⁆, x⁆ * (t * ⁅d x, x⁆) := by
      noncomm_ring [Ring.lie_def]
    rwa [hid]
  have hbI : ⁅d x, x⁆ * ⁅t, x⁆ * ⁅d x, x⁆ ∈ I :=
    I.mul_mem_right _ ⁅d x, x⁆ (I.mul_mem_right ⁅d x, x⁆ ⁅t, x⁆ haI)
  refine hT.mem_of_forall_mem_mul_mul_mem hbI fun w hw ↦ ?_
  simpa only [mul_assoc] using hprod ⁅t, x⁆ (lie_mem_left ht x) (⁅d x, x⁆ * w)
    (I.mul_mem_left ⁅d x, x⁆ w hw)

private lemma vukman_eq_9_1 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅⁅d x, x⁆, x⁆ ∈ T) {x y z w t : R}
    (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    ⁅d x, x⁆ * w * ⁅d x, x⁆ * y * d x * ⁅z, x⁆ * ⁅d x, x⁆ * t * ⁅d x, x⁆ +
      ⁅d x, x⁆ * w * ⁅d x, x⁆ * y * ⁅d x, x⁆ * z * ⁅d x, x⁆ * t * ⁅d x, x⁆ +
      ⁅d x, x⁆ * w * ⁅d x, x⁆ * ⁅y, x⁆ * d x * z * ⁅d x, x⁆ * t * ⁅d x, x⁆ ∈ T := by
  have hydx := vukman_eq_8_1 d hchar h hx (I.mul_mem_right y (d x) hy) hz
  have hcomb := T.mul_mem_right _ (t * ⁅d x, x⁆) (T.mul_mem_left (⁅d x, x⁆ * w) _ hydx)
  have hid : ⁅d x, x⁆ * w * ⁅d x, x⁆ * y * d x * ⁅z, x⁆ * ⁅d x, x⁆ * t * ⁅d x, x⁆ +
      ⁅d x, x⁆ * w * ⁅d x, x⁆ * y * ⁅d x, x⁆ * z * ⁅d x, x⁆ * t * ⁅d x, x⁆ +
      ⁅d x, x⁆ * w * ⁅d x, x⁆ * ⁅y, x⁆ * d x * z * ⁅d x, x⁆ * t * ⁅d x, x⁆ =
      (⁅d x, x⁆ * w) *
        (⁅d x, x⁆ * (y * d x) * ⁅z, x⁆ * ⁅d x, x⁆ +
          ⁅d x, x⁆ * ⁅y * d x, x⁆ * z * ⁅d x, x⁆) *
        (t * ⁅d x, x⁆) := by
    noncomm_ring [Ring.lie_def]
  rwa [hid]

private lemma vukman_eq_10 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅⁅d x, x⁆, x⁆ ∈ T) {x y z : R} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    (3 : ℕ) • (⁅d x, x⁆ * y * ⁅z, x⁆) + (2 : ℕ) • (d x * ⁅y, x⁆ * ⁅z, x⁆) +
      d x * y * ⁅⁅z, x⁆, x⁆ ∈ T := by
  have hxy := vukman_eq_4 d hchar h hx (I.mul_mem_left x y hy) hz
  have hx_y := T.mul_mem_left x _ (vukman_eq_4 d hchar h hx hy hz)
  have hcomb := T.sub_mem hxy hx_y
  have hid : (3 : ℕ) • (⁅d x, x⁆ * y * ⁅z, x⁆) + (2 : ℕ) • (d x * ⁅y, x⁆ * ⁅z, x⁆) +
      d x * y * ⁅⁅z, x⁆, x⁆ =
      (⁅d x, x * y⁆ * ⁅z, x⁆ + ⁅x * y, x⁆ * ⁅d x, z⁆ + (2 : ℕ) • (⁅d (x * y), x⁆ * ⁅z, x⁆) +
        d (x * y) * ⁅⁅z, x⁆, x⁆ + (2 : ℕ) • (⁅x * y, x⁆ * ⁅d z, x⁆) +
        ⁅⁅x * y, x⁆, x⁆ * d z) -
      x * (⁅d x, y⁆ * ⁅z, x⁆ + ⁅y, x⁆ * ⁅d x, z⁆ + (2 : ℕ) • (⁅d y, x⁆ * ⁅z, x⁆) +
        d y * ⁅⁅z, x⁆, x⁆ + (2 : ℕ) • (⁅y, x⁆ * ⁅d z, x⁆) + ⁅⁅y, x⁆, x⁆ * d z) := by
    noncomm_ring [Ring.lie_def, d.leibniz]
  rwa [hid]

private lemma vukman_eq_11 {I T : TwoSidedIdeal R} (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅⁅d x, x⁆, x⁆ ∈ T) {x y z : R} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    (3 : ℕ) • (⁅d x, x⁆ * y * z * ⁅d x, x⁆) + (2 : ℕ) • (d x * ⁅y, x⁆ * z * ⁅d x, x⁆) +
      (2 : ℕ) • (d x * y * ⁅z, x⁆ * ⁅d x, x⁆) ∈ T := by
  have hzdx := vukman_eq_10 d hchar h hx hy (I.mul_mem_right z (d x) hz)
  have hz_dx := T.mul_mem_right _ (d x) (vukman_eq_10 d hchar h hx hy hz)
  have h0 := T.mul_mem_left (d x * y * z) _ (h x hx)
  have hcomb := T.sub_mem (T.sub_mem hzdx hz_dx) h0
  have hid : (3 : ℕ) • (⁅d x, x⁆ * y * z * ⁅d x, x⁆) +
      (2 : ℕ) • (d x * ⁅y, x⁆ * z * ⁅d x, x⁆) + (2 : ℕ) • (d x * y * ⁅z, x⁆ * ⁅d x, x⁆) =
      ((3 : ℕ) • (⁅d x, x⁆ * y * ⁅z * d x, x⁆) + (2 : ℕ) • (d x * ⁅y, x⁆ * ⁅z * d x, x⁆) +
        d x * y * ⁅⁅z * d x, x⁆, x⁆) -
      ((3 : ℕ) • (⁅d x, x⁆ * y * ⁅z, x⁆) + (2 : ℕ) • (d x * ⁅y, x⁆ * ⁅z, x⁆) +
        d x * y * ⁅⁅z, x⁆, x⁆) * d x -
      (d x * y * z) * ⁅⁅d x, x⁆, x⁆ := by
    noncomm_ring [Ring.lie_def]
  rwa [hid]

private lemma vukman_eq_11_1 {I T : TwoSidedIdeal R} [T.IsSemiprime] (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅⁅d x, x⁆, x⁆ ∈ T) {x z t : R} (hx : x ∈ I) (hz : z ∈ I) (ht : t ∈ I) :
    (3 : ℕ) • (⁅d x, x⁆ * z * ⁅d x, x⁆ * t * ⁅d x, x⁆) +
      (2 : ℕ) • (d x * ⁅z, x⁆ * ⁅d x, x⁆ * t * ⁅d x, x⁆) ∈ T := by
  have hat := vukman_eq_11 d hchar h hx hz (I.mul_mem_left ⁅d x, x⁆ t ht)
  have h82 := T.nsmul_mem 2 (T.mul_mem_left (d x * z) _ (vukman_eq_8_2 d hchar h hx ht))
  have h0 := T.nsmul_mem 2
    (T.mul_mem_right _ (t * ⁅d x, x⁆) (T.mul_mem_left (d x * z) _ (h x hx)))
  have hcomb := T.sub_mem (T.sub_mem hat h82) h0
  have hid : (3 : ℕ) • (⁅d x, x⁆ * z * ⁅d x, x⁆ * t * ⁅d x, x⁆) +
      (2 : ℕ) • (d x * ⁅z, x⁆ * ⁅d x, x⁆ * t * ⁅d x, x⁆) =
      ((3 : ℕ) • (⁅d x, x⁆ * z * (⁅d x, x⁆ * t) * ⁅d x, x⁆) +
        (2 : ℕ) • (d x * ⁅z, x⁆ * (⁅d x, x⁆ * t) * ⁅d x, x⁆) +
        (2 : ℕ) • (d x * z * ⁅⁅d x, x⁆ * t, x⁆ * ⁅d x, x⁆)) -
      (2 : ℕ) • ((d x * z) * (⁅d x, x⁆ * ⁅t, x⁆ * ⁅d x, x⁆)) -
      (2 : ℕ) • ((d x * z) * ⁅⁅d x, x⁆, x⁆ * (t * ⁅d x, x⁆)) := by
    noncomm_ring [Ring.lie_def]
  rwa [hid]

private lemma vukman_eq_12 {I T : TwoSidedIdeal R} [T.IsSemiprime] (d : RingDerivation R)
    (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅⁅d x, x⁆, x⁆ ∈ T) {x w y : R} (hx : x ∈ I) (hw : w ∈ I) (hy : y ∈ I) :
    (3 : ℕ) • (⁅d x, x⁆ * w * ⁅d x, x⁆ * y * ⁅d x, x⁆) +
      (2 : ℕ) • (⁅d x, x⁆ * w * ⁅d x, x⁆ * ⁅y, x⁆ * d x) ∈ T := by
  have hwI : w * ⁅d x, x⁆ ∈ I := I.mul_mem_right w ⁅d x, x⁆ hw
  have hdxw := vukman_eq_5 d hchar h hx (I.mul_mem_left (d x) (w * ⁅d x, x⁆) hwI) hy
  have hdx_w := T.mul_mem_left (d x) _ (vukman_eq_5 d hchar h hx hwI hy)
  have h0a := T.mul_mem_right _ ((w * ⁅d x, x⁆) * y * d x) (h x hx)
  have h82 := T.nsmul_mem 2 (T.mul_mem_right _ (y * d x) (vukman_eq_8_2 d hchar h hx hw))
  have h0b := T.nsmul_mem 2
    (T.mul_mem_right _ (y * d x) (T.mul_mem_left (⁅d x, x⁆ * w) _ (h x hx)))
  have hcomb := T.sub_mem (T.sub_mem (T.sub_mem (T.sub_mem hdxw hdx_w) h0a) h82) h0b
  have hid : (3 : ℕ) • (⁅d x, x⁆ * w * ⁅d x, x⁆ * y * ⁅d x, x⁆) +
      (2 : ℕ) • (⁅d x, x⁆ * w * ⁅d x, x⁆ * ⁅y, x⁆ * d x) =
      ((3 : ℕ) • (⁅d x * (w * ⁅d x, x⁆), x⁆ * y * ⁅d x, x⁆) +
        (2 : ℕ) • (⁅d x * (w * ⁅d x, x⁆), x⁆ * ⁅y, x⁆ * d x) +
        ⁅⁅d x * (w * ⁅d x, x⁆), x⁆, x⁆ * y * d x) -
      d x * ((3 : ℕ) • (⁅w * ⁅d x, x⁆, x⁆ * y * ⁅d x, x⁆) +
        (2 : ℕ) • (⁅w * ⁅d x, x⁆, x⁆ * ⁅y, x⁆ * d x) +
        ⁅⁅w * ⁅d x, x⁆, x⁆, x⁆ * y * d x) -
      ⁅⁅d x, x⁆, x⁆ * ((w * ⁅d x, x⁆) * y * d x) -
      (2 : ℕ) • ((⁅d x, x⁆ * ⁅w, x⁆ * ⁅d x, x⁆) * (y * d x)) -
      (2 : ℕ) • ((⁅d x, x⁆ * w) * ⁅⁅d x, x⁆, x⁆ * (y * d x)) := by
    noncomm_ring [Ring.lie_def]
  rwa [hid]

/-- **Semiprime-ideal Vukman commuting derivation theorem**: if $T$ is a semiprime two-sided ideal
of a (possibly non-unital) associative ring $R$ such that $R / T$ is $2$-torsion-free, and a
derivation $d : R \to R$ satisfies $\lbrack \lbrack d(x), x \rbrack, x \rbrack \in T$ for every
element $x$ of a two-sided ideal $I$, then $d$ is $T$-commuting on $I$
($\lbrack d(x), x \rbrack \in T$ for all $x \in I$). -/
theorem isIdealCommutingOn_of_forall_lie_lie_mem (I T : TwoSidedIdeal R) [T.IsSemiprime]
    (d : RingDerivation R) (hchar : ∀ x : R ⧸ T, (2 : ℕ) • x = 0 → x = 0)
    (h : ∀ x ∈ I, ⁅⁅d x, x⁆, x⁆ ∈ T) :
    Ring.IsIdealCommutingOn d T I := by
  intro x hx
  let a : R := ⁅d x, x⁆
  have haI : a ∈ I := lie_mem_right (d x) hx
  have h5 : ∀ w y z t : R, w ∈ I → y ∈ I → z ∈ I → t ∈ I →
      a * w * a * y * a * z * a * t * a ∈ T := by
    intro w y z t hw hy hz ht
    apply mem_of_two_nsmul_mem hchar
    apply mem_of_two_nsmul_mem hchar
    have h11 := T.mul_mem_left (a * w * a * y) _ (vukman_eq_11_1 d hchar h hx hz ht)
    have h12 := T.mul_mem_right _ (z * a * t * a) (vukman_eq_12 d hchar h hx hw hy)
    have h91 := T.nsmul_mem 2 (vukman_eq_9_1 d hchar h (w := w) (t := t) hx hy hz)
    have hcomb := T.sub_mem (T.add_mem h11 h12) h91
    have hid : (2 : ℕ) • ((2 : ℕ) • (a * w * a * y * a * z * a * t * a)) =
        (a * w * a * y) *
          ((3 : ℕ) • (a * z * a * t * a) + (2 : ℕ) • (d x * ⁅z, x⁆ * a * t * a)) +
        ((3 : ℕ) • (a * w * a * y * a) + (2 : ℕ) • (a * w * a * ⁅y, x⁆ * d x)) *
          (z * a * t * a) -
        (2 : ℕ) • (a * w * a * y * d x * ⁅z, x⁆ * a * t * a +
          a * w * a * y * a * z * a * t * a +
          a * w * a * ⁅y, x⁆ * d x * z * a * t * a) := by
      noncomm_ring
    rwa [hid]
  have hT : T.IsSemiprime := inferInstance
  refine hT.mem_of_forall_mem_mul_mul_mem haI fun u hu ↦ ?_
  have hbI : a * u * a ∈ I := I.mul_mem_right (a * u) a (I.mul_mem_left a u hu)
  refine hT.mem_of_forall_mem_mul_mul_mem hbI fun s hs ↦ ?_
  have hcI : (a * u * a) * s * (a * u * a) ∈ I :=
    I.mul_mem_right _ (a * u * a) (I.mul_mem_left (a * u * a) s hs)
  refine hT.mem_of_forall_mem_mul_mul_mem hcI fun r hr ↦ ?_
  have hwI : u * (a * s) ∈ I := I.mul_mem_right u (a * s) hu
  have htI : u * (a * s * a * u) ∈ I := I.mul_mem_right u (a * s * a * u) hu
  simpa only [mul_assoc] using h5 (u * (a * s)) u r (u * (a * s * a * u)) hwI hu hr htI

/-- Elementwise $2$-torsion-free formulation of
`Papers.arxiv_2502_17965.isIdealCommutingOn_of_forall_lie_lie_mem`: if
$(2 : \mathbb{N}) \bullet x \in T$ implies $x \in T$ for all $x \in R$, and
$\lbrack \lbrack d(x), x \rbrack, x \rbrack \in T$ for all $x \in I$, then $d$ is $T$-commuting
on $I$. -/
theorem isIdealCommutingOn_of_forall_lie_lie_mem' (I T : TwoSidedIdeal R) [T.IsSemiprime]
    (d : RingDerivation R) (hchar : ∀ x : R, (2 : ℕ) • x ∈ T → x ∈ T)
    (h : ∀ x ∈ I, ⁅⁅d x, x⁆, x⁆ ∈ T) :
    Ring.IsIdealCommutingOn d T I := by
  refine isIdealCommutingOn_of_forall_lie_lie_mem I T d (fun x hx ↦ ?_) h
  obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective T x
  rw [← map_nsmul, TwoSidedIdeal.Quotient.eq_zero_iff_mem] at hx
  exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (hchar a hx)

end VukmanTheorem

end Papers.arxiv_2502_17965
