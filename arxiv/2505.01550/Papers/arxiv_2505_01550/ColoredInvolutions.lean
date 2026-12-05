module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moussa Ahmia, José L. Ramírez, Diego
   Villamizar, "Inversions in Colored Permutations, Derangements, and Involutions",
   arXiv:2505.01550, https://arxiv.org/abs/2505.01550, DOI:
   https://doi.org/10.1016/j.aam.2025.102999. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01550.ColoredPerm
public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import PaperLib.Combinatorics.Derangements.Rencontre
import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# Colored Involutions, Enumeration, and Exponential Generating Function

This module formalizes the first half of Section 5 of `main.tex`
(`arXiv:2505.01550`), studying the set $I_{c,n}$ of colored involutions in $G_{c,n}$:

* `Papers.arxiv_2505_01550.IsColoredInvolution`: predicate $\sigma^2 = 1$ on `ColoredPerm c n`,
  with equivariant cycle characterization (`isColoredInvolution_iff_toEquiv`), fixed-point and
  2-cycle color conditions (`col_fixed_cases`, `col_add_col_eq_zero_or_eq_card`,
  `isColoredInvolution_iff_char`), and concrete $G_{3,5}$ examples (`perm52143Example`,
  `involution21435Example`).
* `Papers.arxiv_2505_01550.coloredInvolutions`, `coloredInvolutionCount`: the finset $I_{c,n}$
  and its cardinality $r_n^{(c)}$.
* `Papers.arxiv_2505_01550.coloredInvolutionCount_eq_sum` and `egf_coloredInvolutionCount`:
  the closed-form summation formula for $r_n^{(c)}$ and its exponential generating function
  $\exp\left(\frac{((-1)^c + 3)x + c x^2}{2}\right)$.
* Table 3 verifications and erratum witnesses (`table3_checks_c1`, `table3_checks_c2`,
  `table3_checks_c3`, `table3_c7_erratum_witness`).

## Source correspondence

Section 5 of `main.tex` (`arXiv:2505.01550`), lines 672–731:
* Lines 674–680: `perm52143Example`, `toEquiv_perm52143Example`,
  `not_isColoredInvolution_perm52143Example`, `involution21435Example`,
  `isColoredInvolution_involution21435Example`, `toEquiv_involution21435Example`.
* Lines 681–696: `IsColoredInvolution`, `isColoredInvolution_iff`, `col_fixed_cases`,
  `col_add_col_eq_zero_or_eq_card`, `isColoredInvolution_iff_char`, `coloredInvolutions`,
  `coloredInvolutionCount`.
* Lines 698–715: `coloredInvolutionCount_eq_sum_nat`, `coloredInvolutionCount_eq_sum`,
  `egf_coloredInvolutionCount`.
* Lines 717–731 (Table 3): `table3_checks_c1`, `table3_checks_c2`, `table3_checks_c3`,
  `table3_c7_erratum_witness`.

## Formalization Notes

* Line 679 prints the cycle decomposition of `involution21435Example` ($21\overline{\overline{4}}\,
  \overline{3}\,5 \in G_{3,5}$) with $(\overline{\overline{3}}\,\overline{5})(5)(\overline{4})
  (\overline{\overline{5}})$, whereas $\sigma(\overline{\overline{3}}) = \overline{4}$,
  $\sigma(\overline{4}) = \overline{\overline{3}}$, and $\sigma(\overline{5}) = \overline{5}$; the
  true disjoint cycles are $(1\,2)(\overline{1}\,\overline{2})(\overline{\overline{1}}\,
  \overline{\overline{2}})(3\,\overline{\overline{4}})(\overline{3}\,4)(\overline{\overline{3}}\,
  \overline{4})(5)(\overline{5})(\overline{\overline{5}})$ (`toEquiv_involution21435Example`).
* Table 3 (lines 718–731) headers columns $n = 1, \dots, 7$ while displaying the shifted values
  $r_0^{(c)}, \dots, r_6^{(c)}$ starting at $n = 0$, omits the label $c = 2$ (shifting the
  $c = 2, \dots, 6$ rows onto labels $c = 3, \dots, 7$), and omits the $c = 7$ data row
  (`1, 1, 8, 22, 190, 806, 7456`).
-/

public section

namespace Papers.arxiv_2505_01550

open ColoredPerm

section Characterization

variable {c n : ℕ} [NeZero c]

/-- A colored permutation $\sigma \in G_{c,n}$ is a colored involution if $\sigma^2 = 1$. -/
def IsColoredInvolution (σ : ColoredPerm c n) : Prop := σ ^ 2 = 1

theorem isColoredInvolution_def (σ : ColoredPerm c n) :
    IsColoredInvolution σ ↔ σ ^ 2 = 1 := by rfl

instance instDecidablePredIsColoredInvolution :
    DecidablePred (IsColoredInvolution (c := c) (n := n)) :=
  fun σ ↦ decidable_of_iff (σ ^ 2 = 1) (isColoredInvolution_def σ).symm

@[simp] theorem isColoredInvolution_one : IsColoredInvolution (1 : ColoredPerm c n) := by
  rw [isColoredInvolution_def, one_pow]

/-- Equivalence between `IsColoredInvolution σ` and `σ.toEquiv ^ 2 = 1` on `Fin n × Fin c`. -/
theorem isColoredInvolution_iff_toEquiv (σ : ColoredPerm c n) :
    IsColoredInvolution σ ↔ σ.toEquiv ^ 2 = 1 := by
  rw [isColoredInvolution_def, ← ColoredPerm.toEquiv_injective.eq_iff, map_pow, map_one]

/-- Componentwise characterization of colored involutions in terms of `σ.perm` and `σ.col`. -/
theorem isColoredInvolution_iff (σ : ColoredPerm c n) :
    IsColoredInvolution σ ↔
      σ.perm ^ 2 = 1 ∧ ∀ i : Fin n, σ.col (σ.perm i) + σ.col i = 0 := by
  rw [isColoredInvolution_def, sq, ColoredPerm.ext_iff, ColoredPerm.mul_perm,
    ColoredPerm.one_perm, sq]
  refine and_congr Iff.rfl ?_
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [ColoredPerm.mul_col, ColoredPerm.one_col]

namespace IsColoredInvolution

theorem perm_sq_eq_one {σ : ColoredPerm c n} (hσ : IsColoredInvolution σ) : σ.perm ^ 2 = 1 :=
  ((isColoredInvolution_iff σ).mp hσ).1

theorem perm_apply_apply {σ : ColoredPerm c n} (hσ : IsColoredInvolution σ) (i : Fin n) :
    σ.perm (σ.perm i) = i := by
  have h := hσ.perm_sq_eq_one; rw [sq] at h; exact DFunLike.congr_fun h i

theorem perm_symm_eq {σ : ColoredPerm c n} (hσ : IsColoredInvolution σ) : σ.perm⁻¹ = σ.perm :=
  inv_eq_iff_mul_eq_one.mpr (by rw [← sq]; exact hσ.perm_sq_eq_one)

theorem col_add_col_perm {σ : ColoredPerm c n} (hσ : IsColoredInvolution σ) (i : Fin n) :
    σ.col (σ.perm i) + σ.col i = 0 :=
  ((isColoredInvolution_iff σ).mp hσ).2 i

/-- Fixed-point divisibility condition: if `σ.perm a = a`, then `2 * (σ.col a).val ≡ 0 [MOD c]`.
-/
theorem two_mul_col_mod_eq_zero_of_perm_eq {σ : ColoredPerm c n} (hσ : IsColoredInvolution σ)
    {a : Fin n} (ha : σ.perm a = a) : 2 * (σ.col a).val % c = 0 := by
  have h := hσ.col_add_col_perm a; rw [ha] at h
  have hv := congrArg Fin.val h; rw [Fin.val_add, Fin.val_zero] at hv
  simpa [two_mul] using hv

end IsColoredInvolution

private lemma fin_add_self_eq_zero_iff (x : Fin c) :
    x + x = 0 ↔ x.val = 0 ∨ (Even c ∧ x.val = c / 2) := by
  constructor
  · intro h
    have hv := congrArg Fin.val h; rw [Fin.val_add, Fin.val_zero] at hv
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hv
    have hlt : x.val + x.val < 2 * c := by have := x.isLt; omega
    rcases k with _ | _ | k
    · left; omega
    · right
      have h2 : x.val + x.val = c := by omega
      exact ⟨⟨x.val, by omega⟩, by omega⟩
    · exfalso; nlinarith
  · rintro (h0 | ⟨⟨m, hm⟩, hhalf⟩)
    · ext; change (x.val + x.val) % c = 0; simp [h0]
    · ext
      have hval : x.val = m := by omega
      simp [Fin.val_add, hval, hm, ← two_mul]

private lemma fin_add_eq_zero_iff (x y : Fin c) :
    x + y = 0 ↔ x.val + y.val = 0 ∨ x.val + y.val = c := by
  constructor
  · intro h
    have hv := congrArg Fin.val h; rw [Fin.val_add, Fin.val_zero] at hv
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hv
    have hlt : x.val + y.val < 2 * c := by have := x.isLt; have := y.isLt; omega
    rcases k with _ | _ | k
    · left; omega
    · right; omega
    · exfalso; nlinarith
  · rintro (h0 | hc)
    · ext; simp [Fin.val_add, h0]
    · ext; simp [Fin.val_add, hc]

namespace IsColoredInvolution

/-- Fixed-point color characterization: if `σ.perm a = a`, then `σ.col a` is `0`, or `c` is even
and `(σ.col a).val = c / 2`. -/
theorem col_fixed_cases {σ : ColoredPerm c n} (hσ : IsColoredInvolution σ)
    {a : Fin n} (ha : σ.perm a = a) :
    (σ.col a).val = 0 ∨ (Even c ∧ (σ.col a).val = c / 2) := by
  have h := hσ.col_add_col_perm a; rw [ha] at h
  exact (fin_add_self_eq_zero_iff (σ.col a)).mp h

/-- Two-cycle condition on the underlying permutation: if `σ.perm a = b`, then `σ.perm b = a`. -/
theorem perm_eq_swap_of_perm_eq {σ : ColoredPerm c n} (hσ : IsColoredInvolution σ)
    {a b : Fin n} (hab : σ.perm a = b) : σ.perm b = a := by
  rw [← hab]; exact hσ.perm_apply_apply a

/-- Two-cycle color characterization: if `σ.perm a = b`, then
`(σ.col a).val + (σ.col b).val` equals `0` or `c`. -/
theorem col_add_col_eq_zero_or_eq_card {σ : ColoredPerm c n} (hσ : IsColoredInvolution σ)
    {a b : Fin n} (hab : σ.perm a = b) :
    (σ.col a).val + (σ.col b).val = 0 ∨ (σ.col a).val + (σ.col b).val = c := by
  have h := hσ.col_add_col_perm a; rw [hab, add_comm] at h
  exact (fin_add_eq_zero_iff (σ.col a) (σ.col b)).mp h

end IsColoredInvolution

/-- Full cycle-and-color characterization of colored involutions: `σ.perm` has only cycles of
length at most two, fixed points have color `0` or `c / 2` (for even `c`), and 2-cycles have
colors summing to `0` or `c`. -/
theorem isColoredInvolution_iff_char (σ : ColoredPerm c n) :
    IsColoredInvolution σ ↔
      (∀ a : Fin n, σ.perm (σ.perm a) = a) ∧
        (∀ a : Fin n, σ.perm a = a →
          (σ.col a).val = 0 ∨ (Even c ∧ (σ.col a).val = c / 2)) ∧
        (∀ a b : Fin n, σ.perm a = b → a ≠ b →
          (σ.col a).val + (σ.col b).val = 0 ∨ (σ.col a).val + (σ.col b).val = c) := by
  refine ⟨fun hσ ↦ ⟨hσ.perm_apply_apply, fun a ha ↦ hσ.col_fixed_cases ha,
      fun a b hab _ ↦ hσ.col_add_col_eq_zero_or_eq_card hab⟩, ?_⟩
  rintro ⟨hperm, hfix, hswap⟩
  rw [isColoredInvolution_iff]
  refine ⟨Equiv.Perm.ext fun a ↦ by simp [sq, hperm a], fun i ↦ ?_⟩
  by_cases hi : σ.perm i = i
  · rw [hi]; exact (fin_add_self_eq_zero_iff (σ.col i)).mpr (hfix i hi)
  · rw [add_comm]
    exact (fin_add_eq_zero_iff (σ.col i) (σ.col (σ.perm i))).mpr
      (hswap i (σ.perm i) rfl (Ne.symm hi))

end Characterization

section InvolutionCounts

/-- The finset $I_{c,n}$ of all colored involutions in $G_{c,n}$. -/
def coloredInvolutions (c n : ℕ) [NeZero c] : Finset (ColoredPerm c n) :=
  Finset.univ.filter IsColoredInvolution

theorem coloredInvolutions_def (c n : ℕ) [NeZero c] :
    coloredInvolutions c n = Finset.univ.filter IsColoredInvolution := by rfl

@[simp] theorem mem_coloredInvolutions_iff {c n : ℕ} [NeZero c] (σ : ColoredPerm c n) :
    σ ∈ coloredInvolutions c n ↔ IsColoredInvolution σ := by simp [coloredInvolutions_def]

/-- The number $r_n^{(c)} = |I_{c,n}|$ of colored involutions of size $n$ with $c$ colors. -/
def coloredInvolutionCount (c n : ℕ) [NeZero c] : ℕ := (coloredInvolutions c n).card

theorem coloredInvolutionCount_def (c n : ℕ) [NeZero c] :
    coloredInvolutionCount c n = (coloredInvolutions c n).card := by rfl

@[simp] theorem coloredInvolutionCount_zero (c : ℕ) [NeZero c] :
    coloredInvolutionCount c 0 = 1 := by
  have huniv : coloredInvolutions c 0 = {1} := by
    ext σ; simp only [mem_coloredInvolutions_iff, Finset.mem_singleton]
    refine ⟨fun _ ↦ ?_, fun h ↦ h ▸ isColoredInvolution_one⟩
    exact ColoredPerm.ext (Equiv.Perm.ext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i)
  rw [coloredInvolutionCount_def, huniv, Finset.card_singleton]

end InvolutionCounts

section Examples

/-- The colored permutation $\overline{\overline{5}}\,2\,\overline{1}\,\overline{\overline{4}}\,
\overline{3} \in G_{3,5}$. -/
@[expose] def perm52143Example : ColoredPerm 3 5 where
  perm := Equiv.swap 0 4 * Equiv.swap 2 4
  col := ![2, 0, 1, 2, 1]

/-- Cycle verification for `perm52143Example.toEquiv`: one 9-cycle, three fixed points, and one
3-cycle on `Fin 5 × Fin 3`. -/
theorem toEquiv_perm52143Example :
    perm52143Example.toEquiv (0, 0) = (4, 2) ∧ perm52143Example.toEquiv (4, 2) = (2, 0) ∧
      perm52143Example.toEquiv (2, 0) = (0, 1) ∧ perm52143Example.toEquiv (0, 1) = (4, 0) ∧
      perm52143Example.toEquiv (4, 0) = (2, 1) ∧ perm52143Example.toEquiv (2, 1) = (0, 2) ∧
      perm52143Example.toEquiv (0, 2) = (4, 1) ∧ perm52143Example.toEquiv (4, 1) = (2, 2) ∧
      perm52143Example.toEquiv (2, 2) = (0, 0) ∧ perm52143Example.toEquiv (1, 0) = (1, 0) ∧
      perm52143Example.toEquiv (1, 1) = (1, 1) ∧ perm52143Example.toEquiv (1, 2) = (1, 2) ∧
      perm52143Example.toEquiv (3, 0) = (3, 2) ∧ perm52143Example.toEquiv (3, 2) = (3, 1) ∧
      perm52143Example.toEquiv (3, 1) = (3, 0) := by simp only [toEquiv_apply]; decide

theorem not_isColoredInvolution_perm52143Example : ¬ IsColoredInvolution perm52143Example := by
  rw [isColoredInvolution_def]; decide

/-- The colored involution $2\,1\,\overline{\overline{4}}\,\overline{3}\,5 \in G_{3,5}$. -/
@[expose] def involution21435Example : ColoredPerm 3 5 where
  perm := Equiv.swap 0 1 * Equiv.swap 2 3; col := ![0, 0, 2, 1, 0]

theorem isColoredInvolution_involution21435Example :
    IsColoredInvolution involution21435Example := by rw [isColoredInvolution_def]; decide

/-- Complete 15-entry cycle verification of `involution21435Example.toEquiv` on `Fin 5 × Fin 3`.
-/
theorem toEquiv_involution21435Example :
    involution21435Example.toEquiv (0, 0) = (1, 0) ∧
      involution21435Example.toEquiv (1, 0) = (0, 0) ∧
      involution21435Example.toEquiv (0, 1) = (1, 1) ∧
      involution21435Example.toEquiv (1, 1) = (0, 1) ∧
      involution21435Example.toEquiv (0, 2) = (1, 2) ∧
      involution21435Example.toEquiv (1, 2) = (0, 2) ∧
      involution21435Example.toEquiv (2, 0) = (3, 2) ∧
      involution21435Example.toEquiv (3, 2) = (2, 0) ∧
      involution21435Example.toEquiv (2, 1) = (3, 0) ∧
      involution21435Example.toEquiv (3, 0) = (2, 1) ∧
      involution21435Example.toEquiv (2, 2) = (3, 1) ∧
      involution21435Example.toEquiv (3, 1) = (2, 2) ∧
      involution21435Example.toEquiv (4, 0) = (4, 0) ∧
      involution21435Example.toEquiv (4, 1) = (4, 1) ∧
      involution21435Example.toEquiv (4, 2) = (4, 2) := by
  simp only [toEquiv_apply]; decide

end Examples

section Enumeration

/-- Number of self-negating colors (`y + y = 0` in `Fin c`) at a fixed point: `2` when `c` is
even, and `1` when `c` is odd. -/
def fixedColorCount (c : ℕ) : ℕ := if Even c then 2 else 1

theorem fixedColorCount_def (c : ℕ) : fixedColorCount c = if Even c then 2 else 1 := by rfl

theorem cast_fixedColorCount_rat (c : ℕ) :
    (fixedColorCount c : ℚ) = (3 + (-1 : ℚ) ^ c) / 2 := by
  rw [fixedColorCount_def]
  by_cases hc : Even c
  · simp [hc, hc.neg_one_pow]; norm_num
  · have ho : Odd c := Nat.not_even_iff_odd.mp hc; simp [hc, ho.neg_one_pow]; norm_num

private lemma card_fixedColor_subtype (c : ℕ) [NeZero c] :
    Fintype.card {y : Fin c // y + y = 0} = fixedColorCount c := by
  rw [fixedColorCount_def]
  by_cases hc : Even c
  · simp only [hc, ↓reduceIte]
    let y0 : {y : Fin c // y + y = 0} := ⟨0, by simp⟩
    let y1 : {y : Fin c // y + y = 0} :=
      ⟨⟨c / 2, Nat.div_lt_self (NeZero.pos c) (by decide)⟩,
        (fin_add_self_eq_zero_iff _).mpr (Or.inr ⟨hc, rfl⟩)⟩
    have hne : y0 ≠ y1 := fun h ↦ by
      have hv := congrArg (fun z : {y : Fin c // y + y = 0} ↦ z.1.val) h
      rcases hc with ⟨m, hm⟩; have := NeZero.pos c; dsimp [y0, y1] at hv; omega
    have heq : (Finset.univ : Finset {y : Fin c // y + y = 0}) = {y0, y1} := by
      ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases (fin_add_self_eq_zero_iff z.1).mp z.2 with h0 | ⟨_, hh⟩
      · exact Or.inl (Subtype.ext (Fin.ext h0))
      · exact Or.inr (Subtype.ext (Fin.ext hh))
    rw [← Finset.card_univ, heq, Finset.card_pair hne]
  · simp only [hc, ↓reduceIte]
    have : Unique {y : Fin c // y + y = 0} :=
      { default := ⟨0, by simp⟩
        uniq := fun z ↦ by
          rcases (fin_add_self_eq_zero_iff z.1).mp z.2 with h0 | ⟨he, _⟩
          · exact Subtype.ext (Fin.ext h0)
          · exact absurd he hc }
    exact Fintype.card_unique

private noncomputable def permInvolutionFixedEquiv {n : ℕ} (S : Finset (Fin n)) :
    {p : Equiv.Perm (Fin n) // p ^ 2 = 1 ∧ p.fixedPointFinset = S} ≃
      TauCeti.PerfectMatching {x : Fin n // x ∉ S} where
  toFun p :=
    have hp2 : ∀ a, p.1 (p.1 a) = a := fun a ↦ by
      have h := p.2.1; rw [sq] at h; exact DFunLike.congr_fun h a
    have hnot : ∀ {x : Fin n}, x ∉ S → p.1 x ∉ S := fun {x} hx hmem ↦ by
      have hmem' : p.1 x ∈ p.1.fixedPointFinset := by rw [p.2.2]; exact hmem
      rw [Equiv.Perm.mem_fixedPointFinset_iff, hp2 x] at hmem'
      exact hx (by rw [← p.2.2, Equiv.Perm.mem_fixedPointFinset_iff]; exact hmem'.symm)
    TauCeti.PerfectMatching.mk
      { toFun := fun x ↦ ⟨p.1 x.1, hnot x.2⟩
        invFun := fun x ↦ ⟨p.1 x.1, hnot x.2⟩
        left_inv := fun x ↦ Subtype.ext (hp2 x.1)
        right_inv := fun x ↦ Subtype.ext (hp2 x.1) }
      (fun x ↦ Subtype.ext (hp2 x.1))
      (fun x h ↦ by
        have hmem : x.1 ∈ p.1.fixedPointFinset :=
          Equiv.Perm.mem_fixedPointFinset_iff.mpr (congrArg Subtype.val h)
        rw [p.2.2] at hmem; exact x.2 hmem)
  invFun D :=
    ⟨Equiv.Perm.ofSubtype (p := (· ∉ S)) D.val,
      Equiv.Perm.ext fun x ↦ by
        rw [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
        by_cases hx : x ∈ S
        · simp [Equiv.Perm.ofSubtype_apply_of_not_mem (p := (· ∉ S)) D.val (not_not.mpr hx)]
        · have h1 : Equiv.Perm.ofSubtype (p := (· ∉ S)) D.val x = (D.val ⟨x, hx⟩).1 :=
            Equiv.Perm.ofSubtype_apply_of_mem (p := (· ∉ S)) D.val hx
          rw [h1, Equiv.Perm.ofSubtype_apply_of_mem (p := (· ∉ S)) D.val (D.val ⟨x, hx⟩).2]
          exact congrArg Subtype.val (D.apply_apply ⟨x, hx⟩),
      by
        ext x; rw [Equiv.Perm.mem_fixedPointFinset_iff]
        by_cases hx : x ∈ S
        · simp [hx, Equiv.Perm.ofSubtype_apply_of_not_mem (p := (· ∉ S)) D.val (not_not.mpr hx)]
        · simp only [hx, iff_false]
          rw [Equiv.Perm.ofSubtype_apply_of_mem (p := (· ∉ S)) D.val hx]
          exact fun h ↦ D.apply_ne ⟨x, hx⟩ (Subtype.ext h)⟩
  left_inv p := by
    refine Subtype.ext (Equiv.Perm.ext fun x ↦ ?_); dsimp only
    by_cases hx : x ∈ S
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := (· ∉ S)) _ (not_not.mpr hx)]
      symm; rw [← p.2.2, Equiv.Perm.mem_fixedPointFinset_iff] at hx; exact hx
    · rw [Equiv.Perm.ofSubtype_apply_of_mem (p := (· ∉ S)) _ hx, TauCeti.PerfectMatching.val_mk]
      rfl
  right_inv D := by
    refine Subtype.ext (Equiv.ext fun x ↦ Subtype.ext ?_); dsimp only
    rw [TauCeti.PerfectMatching.val_mk]
    exact Equiv.Perm.ofSubtype_apply_of_mem (p := (· ∉ S)) D.val x.2

private abbrev cycleHalf {n : ℕ} {S : Finset (Fin n)}
    (D : TauCeti.PerfectMatching {x : Fin n // x ∉ S}) : Type :=
  {x : {x : Fin n // x ∉ S} // x.1.val < (D.val x).1.val}

private abbrev cycleOther {n : ℕ} {S : Finset (Fin n)}
    (D : TauCeti.PerfectMatching {x : Fin n // x ∉ S}) : Type :=
  {x : {x : Fin n // x ∉ S} // (D.val x).1.val < x.1.val}

private lemma card_cycleHalf_mul_two {n : ℕ} {S : Finset (Fin n)}
    (D : TauCeti.PerfectMatching {x : Fin n // x ∉ S}) :
    2 * Fintype.card (cycleHalf D) = Fintype.card {x : Fin n // x ∉ S} := by
  have eSwap : cycleHalf D ≃ cycleOther D :=
    { toFun := fun x ↦ ⟨D.val x.1, by simpa [D.apply_apply] using x.2⟩
      invFun := fun y ↦ ⟨D.val y.1, by simpa [D.apply_apply] using y.2⟩
      left_inv := fun x ↦ Subtype.ext (D.apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (D.apply_apply y.1) }
  have eSum : cycleHalf D ⊕ cycleOther D ≃ {x : Fin n // x ∉ S} :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦
        if hx : x.1.val < (D.val x).1.val then Sum.inl ⟨x, hx⟩
        else Sum.inr ⟨x, lt_of_le_of_ne (not_lt.mp hx) (fun h ↦
          D.apply_ne x (Subtype.ext (Fin.ext h)))⟩
      left_inv := fun s ↦ by
        rcases s with x | y <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs with h
        · rfl
        · exact absurd x.2 h
        · exact absurd y.2 (not_lt.mpr (le_of_lt h))
        · rfl
      right_inv := fun x ↦ by dsimp only; split_ifs <;> rfl }
  rw [← Fintype.card_congr eSum, Fintype.card_sum, Fintype.card_congr eSwap.symm, two_mul]

private def cycleColorEquiv (c : ℕ) [NeZero c] {n : ℕ} {S : Finset (Fin n)}
    (D : TauCeti.PerfectMatching {x : Fin n // x ∉ S}) :
    {g : {x : Fin n // x ∉ S} → Fin c // ∀ x, g (D.val x) + g x = 0} ≃
      (cycleHalf D → Fin c) where
  toFun g x := g.1 x.1
  invFun h :=
    ⟨fun x ↦ if hx : x.1.val < (D.val x).1.val then h ⟨x, hx⟩
      else -h ⟨D.val x, by
        have hne : (D.val x).1.val ≠ x.1.val := fun h0 ↦ D.apply_ne x (Subtype.ext (Fin.ext h0))
        simpa [D.apply_apply] using lt_of_le_of_ne (not_lt.mp hx) hne⟩,
    fun x ↦ by
      dsimp only
      split_ifs with hx hdx1 hdx2
      · exfalso; rw [D.apply_apply] at hx; exact lt_asymm hdx1 hx
      · rw [add_neg_cancel]
      · have heq : (⟨D.val (D.val x), by
            have hne : (D.val (D.val x)).1.val ≠ (D.val x).1.val :=
              fun h0 ↦ D.apply_ne (D.val x) (Subtype.ext (Fin.ext h0))
            simpa [D.apply_apply] using lt_of_le_of_ne (not_lt.mp hx) hne⟩ : cycleHalf D) =
            ⟨x, hdx2⟩ := Subtype.ext (D.apply_apply x)
        rw [heq, neg_add_cancel]
      · exfalso
        have hne : (D.val x).1.val ≠ x.1.val := fun h0 ↦ D.apply_ne x (Subtype.ext (Fin.ext h0))
        rw [D.apply_apply] at hx; exact hx (lt_of_le_of_ne (not_lt.mp hdx2) hne)⟩
  left_inv g := by
    refine Subtype.ext (funext fun x ↦ ?_); dsimp only
    split_ifs with hx
    · rfl
    · exact (eq_neg_of_add_eq_zero_right (g.property x)).symm
  right_inv h := by
    funext x; dsimp only; split_ifs with hx
    · rfl
    · exact absurd x.2 hx

private lemma permInvolutionFixedEquiv_val_apply {n : ℕ} (S : Finset (Fin n))
    (p : {p : Equiv.Perm (Fin n) // p ^ 2 = 1 ∧ p.fixedPointFinset = S})
    (x : {x : Fin n // x ∉ S}) :
    ((permInvolutionFixedEquiv S p).val x).1 = p.1 x.1 := by
  change ((TauCeti.PerfectMatching.mk _ _ _).val x).1 = _
  rw [TauCeti.PerfectMatching.val_mk]; rfl

private noncomputable def fiberFixedPointSigmaEquiv (c : ℕ) [NeZero c] {n : ℕ}
    (S : Finset (Fin n)) :
    {σ : ColoredPerm c n // IsColoredInvolution σ ∧ σ.perm.fixedPointFinset = S} ≃
      Σ p : {p : Equiv.Perm (Fin n) // p ^ 2 = 1 ∧ p.fixedPointFinset = S},
        (S → {y : Fin c // y + y = 0}) ×
          (cycleHalf (permInvolutionFixedEquiv S p) → Fin c) where
  toFun σ :=
    let p : {p : Equiv.Perm (Fin n) // p ^ 2 = 1 ∧ p.fixedPointFinset = S} :=
      ⟨σ.1.perm, σ.2.1.perm_sq_eq_one, σ.2.2⟩
    let D := permInvolutionFixedEquiv S p
    have hD : ∀ x : {x : Fin n // x ∉ S}, (D.val x).1 = σ.1.perm x.1 :=
      permInvolutionFixedEquiv_val_apply S p
    ⟨p,
      (fun x ↦ ⟨σ.1.col x.1, by
        have hfix : σ.1.perm x.1 = x.1 := by
          have hx : x.1 ∈ σ.1.perm.fixedPointFinset := by rw [σ.2.2]; exact x.2
          exact Equiv.Perm.mem_fixedPointFinset_iff.mp hx
        have h := σ.2.1.col_add_col_perm x.1; rwa [hfix] at h⟩,
      cycleColorEquiv c D ⟨fun x ↦ σ.1.col x.1, fun x ↦ by
        simpa [hD x] using σ.2.1.col_add_col_perm x.1⟩)⟩
  invFun q :=
    let p := q.1; let D := permInvolutionFixedEquiv S p
    let gS := q.2.1; let gC := (cycleColorEquiv c D).symm q.2.2
    let col : Fin n → Fin c := fun x ↦ if hx : x ∈ S then (gS ⟨x, hx⟩).1 else gC.1 ⟨x, hx⟩
    ⟨⟨p.1, col⟩, by
      rw [isColoredInvolution_iff]; refine ⟨p.2.1, fun i ↦ ?_⟩
      by_cases hi : i ∈ S
      · have hfix : p.1 i = i := by
          have hi' : i ∈ p.1.fixedPointFinset := by rw [p.2.2]; exact hi
          exact Equiv.Perm.mem_fixedPointFinset_iff.mp hi'
        simp only [col, hfix, hi, ↓reduceDIte]; exact (gS ⟨i, hi⟩).2
      · have hp2 : ∀ a, p.1 (p.1 a) = a := fun a ↦ by
          have h := p.2.1; rw [sq] at h; exact DFunLike.congr_fun h a
        have hpi : p.1 i ∉ S := fun hmem ↦ by
          have hmem' : p.1 i ∈ p.1.fixedPointFinset := by rw [p.2.2]; exact hmem
          rw [Equiv.Perm.mem_fixedPointFinset_iff, hp2 i] at hmem'
          exact hi (by rw [← p.2.2, Equiv.Perm.mem_fixedPointFinset_iff]; exact hmem'.symm)
        have hval : (⟨p.1 i, hpi⟩ : {x : Fin n // x ∉ S}) = D.val ⟨i, hi⟩ :=
          Subtype.ext (permInvolutionFixedEquiv_val_apply S p ⟨i, hi⟩).symm
        simp only [col, hpi, hi, ↓reduceDIte]; rw [hval]; exact gC.2 ⟨i, hi⟩,
      p.2.2⟩
  left_inv σ := by
    refine Subtype.ext (ColoredPerm.ext rfl (funext fun i ↦ ?_)); dsimp only
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      have heq := Equiv.left_inv (cycleColorEquiv c
        (permInvolutionFixedEquiv S ⟨σ.1.perm, σ.2.1.perm_sq_eq_one, σ.2.2⟩))
      exact congrArg (fun f ↦ f.1 ⟨i, hi⟩) (heq _)
  right_inv q := by
    rcases q with ⟨p, gS, hC⟩
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · funext x; have hx : x.1 ∈ S := x.2; simp [hx]
    · funext y
      change (if hy : y.1.1 ∈ S then (gS ⟨y.1.1, hy⟩).1
        else ((cycleColorEquiv c (permInvolutionFixedEquiv S p)).symm hC).1 ⟨y.1.1, hy⟩) = hC y
      simp only [y.1.2]
      exact congrFun ((cycleColorEquiv c (permInvolutionFixedEquiv S p)).apply_symm_apply hC) y

private lemma card_filter_fixedPointFinset_coloredInvolutions (c : ℕ) [NeZero c] {n : ℕ}
    (S : Finset (Fin n)) :
    ((coloredInvolutions c n).filter fun σ ↦ σ.perm.fixedPointFinset = S).card =
      if (n - S.card) % 2 = 0 then
        fixedColorCount c ^ S.card * c ^ ((n - S.card) / 2) *
          Nat.doubleFactorial (n - S.card - 1)
      else 0 := by
  have hcard_compl : Fintype.card {x : Fin n // x ∉ S} = n - S.card := by
    rw [Fintype.card_of_subtype Sᶜ (fun _ ↦ Finset.mem_compl), Finset.card_compl, Fintype.card_fin]
  have hcard_eq :
      ((coloredInvolutions c n).filter fun σ ↦ σ.perm.fixedPointFinset = S).card =
        Fintype.card
          {σ : ColoredPerm c n // IsColoredInvolution σ ∧ σ.perm.fixedPointFinset = S} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun σ ↦ by simp [mem_coloredInvolutions_iff])
  rw [hcard_eq, Fintype.card_congr (fiberFixedPointSigmaEquiv c S), Fintype.card_sigma]
  have hterm : ∀ p : {p : Equiv.Perm (Fin n) // p ^ 2 = 1 ∧ p.fixedPointFinset = S},
      Fintype.card ((S → {y : Fin c // y + y = 0}) ×
        (cycleHalf (permInvolutionFixedEquiv S p) → Fin c)) =
        fixedColorCount c ^ S.card * c ^ ((n - S.card) / 2) := fun p ↦ by
    rw [Fintype.card_prod, Fintype.card_fun, card_fixedColor_subtype, Fintype.card_coe,
      Fintype.card_fun, Fintype.card_fin]
    have hhalf := card_cycleHalf_mul_two (permInvolutionFixedEquiv S p)
    rw [hcard_compl] at hhalf
    rw [show Fintype.card (cycleHalf (permInvolutionFixedEquiv S p)) = (n - S.card) / 2 by omega]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_congr (permInvolutionFixedEquiv S)]
  split_ifs with hpar
  · obtain ⟨m, hm⟩ : ∃ m, n - S.card = 2 * m := ⟨(n - S.card) / 2, by omega⟩
    have hpm : Fintype.card (TauCeti.PerfectMatching {x : Fin n // x ∉ S}) =
        Nat.doubleFactorial (2 * m - 1) :=
      TauCeti.card_perfectMatching _ (by rw [hcard_compl, hm])
    rw [hpm, show (n - S.card) / 2 = m by omega, hm, mul_comm (Nat.doubleFactorial (2 * m - 1))]
  · have hnot_even : ¬ Even (Fintype.card {x : Fin n // x ∉ S}) := by
      rw [hcard_compl, Nat.even_iff]; exact hpar
    have : IsEmpty (TauCeti.PerfectMatching {x : Fin n // x ∉ S}) :=
      TauCeti.isEmpty_perfectMatching_of_not_even hnot_even
    simp

/-- Closed-form natural-number summation formula for `coloredInvolutionCount c n`. -/
theorem coloredInvolutionCount_eq_sum_nat (c n : ℕ) [NeZero c] :
    coloredInvolutionCount c n =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ (n - k) % 2 = 0),
        n.choose k * fixedColorCount c ^ k * c ^ ((n - k) / 2) *
          Nat.doubleFactorial (n - k - 1) := by
  rw [coloredInvolutionCount_def]
  have hmap : Set.MapsTo (fun σ : ColoredPerm c n ↦ σ.perm.fixedPointFinset)
      (coloredInvolutions c n) (Finset.univ : Finset (Finset (Fin n))) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  simp_rw [card_filter_fixedPointFinset_coloredInvolutions]
  have hpart : (Finset.univ : Finset (Finset (Fin n))) =
      (Finset.range (n + 1)).biUnion
        (fun k ↦ Finset.powersetCard k (Finset.univ : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    exact ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ), rfl⟩
  rw [hpart, Finset.sum_biUnion]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        (if (n - S.card) % 2 = 0 then
          fixedColorCount c ^ S.card * c ^ ((n - S.card) / 2) *
            Nat.doubleFactorial (n - S.card - 1)
        else 0) =
        if (n - k) % 2 = 0 then
          fixedColorCount c ^ k * c ^ ((n - k) / 2) * Nat.doubleFactorial (n - k - 1)
        else 0 := fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    split_ifs <;> ring
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun S hSi hSj ↦
      hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2)

@[simp] theorem coloredInvolutionCount_one (c : ℕ) [NeZero c] :
    coloredInvolutionCount c 1 = fixedColorCount c := by
  rw [coloredInvolutionCount_eq_sum_nat]
  simp [Finset.sum_filter, Finset.sum_range_succ]

private lemma cast_two_mul_doubleFactorial_rat (m : ℕ) :
    (Nat.doubleFactorial (2 * m - 1) : ℚ) =
      ((2 * m).factorial : ℚ) / ((2 : ℚ) ^ m * (m.factorial : ℚ)) := by
  have hden : (2 : ℚ) ^ m * (m.factorial : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hden]; norm_cast; rw [← Nat.doubleFactorial_two_mul]
  cases m with
  | zero => simp
  | succ m =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_eq_mul_doubleFactorial,
      mul_comm]; rfl

/-- Closed-form formula for the number of colored involutions $r_n^{(c)}$:
$$r_n^{(c)} = \sum_{\substack{0 \le k \le n \\ n \equiv k \pmod 2}} \binom{n}{k}
(3 + (-1)^c)^k \frac{c^{(n-k)/2} (n-k)!}{2^{(n+k)/2} ((n-k)/2)!}.$$ -/
theorem coloredInvolutionCount_eq_sum (c n : ℕ) [NeZero c] :
    (coloredInvolutionCount c n : ℚ) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ (n - k) % 2 = 0),
        (n.choose k : ℚ) * (3 + (-1 : ℚ) ^ c) ^ k * (c : ℚ) ^ ((n - k) / 2) *
          ((n - k).factorial : ℚ) /
            ((2 : ℚ) ^ ((n + k) / 2) * (((n - k) / 2).factorial : ℚ)) := by
  rw [coloredInvolutionCount_eq_sum_nat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  have hpar : (n - k) % 2 = 0 := (Finset.mem_filter.mp hk).2
  let m := (n - k) / 2
  have hsub : n - k = 2 * m := by omega
  have hdiv : (n - k) / 2 = m := rfl
  have hadd : (n + k) / 2 = m + k := by omega
  push_cast
  rw [cast_fixedColorCount_rat, hdiv, hsub, hadd, cast_two_mul_doubleFactorial_rat]
  have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [div_pow, pow_add]; field_simp

private lemma exp_subst_add (u v : PowerSeries ℚ)
    (hu : PowerSeries.constantCoeff u = 0) (hv : PowerSeries.constantCoeff v = 0) :
    (PowerSeries.exp ℚ).subst (u + v) =
      (PowerSeries.exp ℚ).subst u * (PowerSeries.exp ℚ).subst v := by
  let X0 : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let X1 : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  have hbi : (PowerSeries.exp ℚ).subst (X0 + X1) =
      (PowerSeries.exp ℚ).subst X0 * (PowerSeries.exp ℚ).subst X1 := by
    ext e
    rw [PowerSeries.coeff_subst_X_zero_add_X_one,
      PowerSeries.coeff_subst_X_zero_subst_mul_X_one]
    simp only [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
    have hbinom : ((e 0 + e 1).choose (e 0) * (e 0).factorial * (e 1).factorial : ℕ) =
        (e 0 + e 1).factorial := by
      simpa [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (e 0) (e 1))
    have h0 : ((e 0).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1 : ((e 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h01 : ((e 0 + e 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcast :
        (((e 0 + e 1).choose (e 0) : ℚ) * ((e 0).factorial : ℚ) * ((e 1).factorial : ℚ)) =
          ((e 0 + e 1).factorial : ℚ) := by exact_mod_cast hbinom
    field_simp; linarith
  let b : Fin 2 → PowerSeries ℚ := ![u, v]
  have hb : MvPowerSeries.HasSubst b :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> [exact hu; exact hv]
  have ha01 : PowerSeries.HasSubst (X0 + X1) :=
    (PowerSeries.HasSubst.X 0).add (PowerSeries.HasSubst.X 1)
  have hx0 : PowerSeries.HasSubst X0 := PowerSeries.HasSubst.X 0
  have hx1 : PowerSeries.HasSubst X1 := PowerSeries.HasSubst.X 1
  have hsub := congrArg (MvPowerSeries.subst b) hbi
  rw [PowerSeries.subst_def, PowerSeries.subst_def, PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply ha01.const hb, MvPowerSeries.subst_mul hb,
    MvPowerSeries.subst_comp_subst_apply hx0.const hb,
    MvPowerSeries.subst_comp_subst_apply hx1.const hb] at hsub
  have hb01 : MvPowerSeries.subst b (X0 + X1) = u + v := by
    rw [MvPowerSeries.subst_add hb, MvPowerSeries.subst_X hb, MvPowerSeries.subst_X hb]; rfl
  have hb0 : MvPowerSeries.subst b X0 = u := by rw [MvPowerSeries.subst_X hb]; rfl
  have hb1 : MvPowerSeries.subst b X1 = v := by rw [MvPowerSeries.subst_X hb]; rfl
  simpa only [hb01, hb0, hb1, ← PowerSeries.subst_def] using hsub

/-- Exponential generating function of $r_n^{(c)}$:
$$\sum_{n \ge 0} r_n^{(c)} \frac{x^n}{n!} =
\exp\left(\frac{((-1)^c + 3)x + c x^2}{2}\right).$$ -/
theorem egf_coloredInvolutionCount (c : ℕ) [NeZero c] :
    PowerSeries.egf (fun n ↦ (coloredInvolutionCount c n : ℚ)) =
      (PowerSeries.exp ℚ).subst
        (((((-1 : ℚ) ^ c + 3) / 2) • (PowerSeries.X : PowerSeries ℚ) +
          ((c : ℚ) / 2) • (PowerSeries.X : PowerSeries ℚ) ^ 2)) := by
  let a : ℚ := ((-1 : ℚ) ^ c + 3) / 2
  let b : ℚ := (c : ℚ) / 2
  let f₁ : ℕ → ℚ := fun k ↦ a ^ k
  let f₂ : ℕ → ℚ := fun j ↦
    if j % 2 = 0 then b ^ (j / 2) * (j.factorial : ℚ) / ((j / 2).factorial : ℚ) else 0
  have hegf1 : PowerSeries.egf f₁ =
      (PowerSeries.exp ℚ).subst (a • (PowerSeries.X : PowerSeries ℚ)) := by
    rw [← PowerSeries.rescale_eq_subst]; ext n; simp [f₁, PowerSeries.coeff_rescale, mul_comm]
  have hegf2 : PowerSeries.egf f₂ =
      (PowerSeries.exp ℚ).subst (b • (PowerSeries.X : PowerSeries ℚ) ^ 2) := by
    have hcomp :
        (PowerSeries.exp ℚ).subst (b • (PowerSeries.X : PowerSeries ℚ) ^ 2) =
          (PowerSeries.rescale b (PowerSeries.exp ℚ)).subst
            ((PowerSeries.X : PowerSeries ℚ) ^ 2) := by
      have hbx : PowerSeries.HasSubst (b • (PowerSeries.X : PowerSeries ℚ)) :=
        PowerSeries.HasSubst.smul_X' b
      have hx2 : PowerSeries.HasSubst ((PowerSeries.X : PowerSeries ℚ) ^ 2) :=
        PowerSeries.HasSubst.X_pow (by decide)
      rw [PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply hbx hx2,
        PowerSeries.subst_smul hx2, PowerSeries.subst_X hx2]
    rw [hcomp]; ext n
    rw [PowerSeries.coeff_egf, PowerSeries.coeff_subst_X_pow (by decide)]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, f₂]
    by_cases h2 : 2 ∣ n
    · have hmod : n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2
      simp only [h2, ↓reduceIte, hmod]
      have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp
    · have hmod : n % 2 ≠ 0 := fun hm ↦ h2 (Nat.dvd_of_mod_eq_zero hm)
      simp [h2, hmod]
  have hmul_sum :
      PowerSeries.egf (fun n ↦ (coloredInvolutionCount c n : ℚ)) =
        PowerSeries.egf f₁ * PowerSeries.egf f₂ := by
    rw [PowerSeries.egf_mul]; ext n; rw [PowerSeries.coeff_egf, PowerSeries.coeff_egf]; congr 1
    rw [coloredInvolutionCount_eq_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun ij ↦ (n.choose ij.1 : ℚ) * f₁ ij.1 * f₂ ij.2), Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [f₁, f₂]
    split_ifs with hpar
    · have h2 : (n - k) = 2 * ((n - k) / 2) := by omega
      have hadd : (n + k) / 2 = (n - k) / 2 + k := by omega
      dsimp only [a, b]; rw [hadd, pow_add, div_pow, div_pow]
      have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
      have h2m : (2 : ℚ) ^ ((n - k) / 2) ≠ 0 := by positivity
      have hmf : (((n - k) / 2).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [show (3 + (-1 : ℚ) ^ c) = (-1 : ℚ) ^ c + 3 by ring]; field_simp
    · simp
  have hu0 : PowerSeries.constantCoeff (a • (PowerSeries.X : PowerSeries ℚ)) = 0 := by simp
  have hv0 : PowerSeries.constantCoeff (b • (PowerSeries.X : PowerSeries ℚ) ^ 2) = 0 := by simp
  rw [hmul_sum, hegf1, hegf2, ← exp_subst_add _ _ hu0 hv0]

end Enumeration

section Table3Checks

/-- Verification of $r_n^{(1)}$ for $0 \le n \le 6$ (`1, 1, 2, 4, 10, 26, 76`). -/
theorem table3_checks_c1 :
    coloredInvolutionCount 1 0 = 1 ∧ coloredInvolutionCount 1 1 = 1 ∧
      coloredInvolutionCount 1 2 = 2 ∧ coloredInvolutionCount 1 3 = 4 ∧
      coloredInvolutionCount 1 4 = 10 ∧ coloredInvolutionCount 1 5 = 26 ∧
      coloredInvolutionCount 1 6 = 76 := by
  simp only [coloredInvolutionCount_eq_sum_nat]; decide

/-- Verification of $r_n^{(2)}$ for $0 \le n \le 6$ (`1, 2, 6, 20, 76, 312, 1384`). -/
theorem table3_checks_c2 :
    coloredInvolutionCount 2 0 = 1 ∧ coloredInvolutionCount 2 1 = 2 ∧
      coloredInvolutionCount 2 2 = 6 ∧ coloredInvolutionCount 2 3 = 20 ∧
      coloredInvolutionCount 2 4 = 76 ∧ coloredInvolutionCount 2 5 = 312 ∧
      coloredInvolutionCount 2 6 = 1384 := by
  simp only [coloredInvolutionCount_eq_sum_nat]; decide

/-- Verification of $r_n^{(3)}$ for $0 \le n \le 6$ (`1, 1, 4, 10, 46, 166, 856`). -/
theorem table3_checks_c3 :
    coloredInvolutionCount 3 0 = 1 ∧ coloredInvolutionCount 3 1 = 1 ∧
      coloredInvolutionCount 3 2 = 4 ∧ coloredInvolutionCount 3 3 = 10 ∧
      coloredInvolutionCount 3 4 = 46 ∧ coloredInvolutionCount 3 5 = 166 ∧
      coloredInvolutionCount 3 6 = 856 := by
  simp only [coloredInvolutionCount_eq_sum_nat]; decide

/-- Erratum witness for Table 3: for $c = 7$, $r_2^{(7)} = 8$ and $r_3^{(7)} = 22$, whereas the
published table omits the $c = 2$ label and prints the $c = 6$ row under $c = 7$ while dropping
the actual $c = 7$ values. -/
theorem table3_c7_erratum_witness :
    coloredInvolutionCount 7 2 = 8 ∧ coloredInvolutionCount 7 3 = 22 ∧
      coloredInvolutionCount 6 2 = 10 ∧ coloredInvolutionCount 6 3 = 44 := by
  simp only [coloredInvolutionCount_eq_sum_nat]; decide

end Table3Checks

end Papers.arxiv_2505_01550
