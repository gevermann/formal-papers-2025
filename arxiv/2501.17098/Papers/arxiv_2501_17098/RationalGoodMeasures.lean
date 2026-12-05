module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Doucha, Dominik Kwietniak, Maciej
   Malicki, Piotr Niemiec, "Automorphism groups of measures on the Cantor space. Part I: Good
   measures and Rokhlin properties", arXiv:2501.17098v1, https://arxiv.org/abs/2501.17098v1, DOI:
   https://doi.org/10.1090/proc/17680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Papers.arxiv_2501_17098.Preliminaries
public import Papers.arxiv_2501_17098.PolishRokhlin
public import Papers.arxiv_2501_17098.GoodMeasures
public import Papers.arxiv_2501_17098.FraisseMeasure
public import Papers.arxiv_2501_17098.Ultrahomogeneous
public import Papers.arxiv_2501_17098.BalancedMatrices
public import Papers.arxiv_2501_17098.RokhlinCriteria
public import Papers.arxiv_2501_17098.CycleTuples
public import Papers.arxiv_2501_17098.CofinalAmalgamation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ring-Like Divisibility and Rational-Valued Good Measures

Formalizes Lemma 5.2 through Corollary 5.8 of Section 5 (`\label{sec:amalgam-2}`, lines 812–888)
of Doucha, Kwietniak, Malicki, and Niemiec (`arXiv:2501.17098`):

1. **Lemma 5.2 (`\label{lem:ringlike-densityproperty}`)**:
   `hasRokhlinProperty_of_isRingLike`: if $\mu$ is a good measure with ring-like $V_\mu$, then
   $\mathrm{Homeo}(2^{\mathbb{N}}, \mu)$ has the Rokhlin property.
2. **Lemma 5.4 (`\label{lem:density-divisibility}`) and Corollaries 5.5–5.6**:
   - `div_nat_mem_of_hasRokhlinProperty`: divisibility of clopen values by denominators $n$ with
     $1/n \in V_\mu$.
   - `eq_zero_one_or_isModuleLike_of_hasRokhlinProperty` (**Corollary 5.5**).
   - `not_hasRokhlinProperty_of_rat_subset_not_isQLike` (**Corollary 5.6**).
3. **Theorem 5.7 / Theorem B (`\label{thm:Q-ring}`) and Corollary 5.8**:
   - `hasStrongRokhlinProperty_iff_hasRokhlinProperty_iff_isRingLike`: for a good measure $\mu$
     with $V_\mu \subseteq \mathbb{Q}$, the strong Rokhlin property, the Rokhlin property, and
     $V_\mu$ being ring-like are equivalent.
   - `primeSupExp` and `hasStrongRokhlinProperty_iff_primeSupExp` (**Corollary 5.8**).

-/

@[expose] public section

namespace Papers.arxiv_2501_17098

open CategoryTheory Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### 4. Lemma 5.2: Ring-Like Clopen Values Imply the Rokhlin Property -/

section Lemma52

/-- Directedness of `CycleTuple V 1` whenever `V` is ring-like. -/
theorem isDirectedCat_cycleTuple_one_of_isRingLike {V : Set ℝ} (hV : IsRingLike V) :
    IsDirectedCat (CycleTuple V 1) := by
  intro c d
  have hc_pos : 0 < c.len := cycleTuple_len_pos zero_lt_one c
  have hd_pos : 0 < d.len := cycleTuple_len_pos zero_lt_one d
  let e := @finProdFinEquiv c.len d.len
  let cd : CycleTuple V 1 :=
    { len := c.len * d.len, val k := c.val (e.symm k).1 * d.val (e.symm k).2
      mult k := c.mult (e.symm k).1 * d.mult (e.symm k).2
      val_mem k := hV.mul_mem (c.val_mem _) (d.val_mem _)
      val_pos k := mul_pos (c.val_pos _) (d.val_pos _)
      mult_pos k := Nat.mul_pos (c.mult_pos _) (d.mult_pos _)
      sum_eq := by
        refine (Equiv.sum_comp e.symm (fun p : Fin c.len × Fin d.len ↦
          ((c.mult p.1 * d.mult p.2 : ℕ) : ℝ) * (c.val p.1 * d.val p.2))).trans ?_
        rw [Fintype.sum_prod_type]
        simp_rw [show ∀ i : Fin c.len,
          (∑ j : Fin d.len, ((c.mult i * d.mult j : ℕ) : ℝ) * (c.val i * d.val j)) =
            ((c.mult i : ℝ) * c.val i) * (∑ j : Fin d.len, (d.mult j : ℝ) * d.val j) from
          fun i ↦ by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring,
          d.sum_eq, mul_one, c.sum_eq] }
  refine ⟨cd, ⟨{
    toFun k := (e.symm k).1, surjective i := ⟨e (i, ⟨0, hd_pos⟩), by simp [e]⟩
    sum_fiber_eq i := by
      refine (Finset.sum_bij (s := Finset.univ) (t := Finset.univ.filter _) (fun j _ ↦ e (i, j))
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩)
        (fun _ _ _ _ h ↦ (Prod.mk.inj (e.injective h)).2)
        (fun k hk ↦ by
          have hi : (e.symm k).1 = i := (Finset.mem_filter.mp hk).2
          refine ⟨(e.symm k).2, Finset.mem_univ _, e.symm.injective ?_⟩
          rw [e.symm_apply_apply]; exact Prod.ext hi.symm rfl)
        (fun _ _ ↦ rfl)).symm.trans ?_
      have h1 : (∑ x : Fin d.len,
          ((cd.mult (e (i, x)) : ℕ) : ℝ) * cd.val (e (i, x))) =
          ∑ x : Fin d.len, ((c.mult i : ℝ) * c.val i) * ((d.mult x : ℝ) * d.val x) :=
        Finset.sum_congr rfl fun x _ ↦ by
          dsimp only [cd]; simp only [e.symm_apply_apply, Nat.cast_mul]; ring
      rw [h1, ← Finset.mul_sum, d.sum_eq, mul_one]
    dvd_mult k := dvd_mul_right _ _ }⟩, ⟨{
    toFun k := (e.symm k).2, surjective j := ⟨e (⟨0, hc_pos⟩, j), by simp [e]⟩
    sum_fiber_eq j := by
      refine (Finset.sum_bij (s := Finset.univ) (t := Finset.univ.filter _) (fun i _ ↦ e (i, j))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩)
        (fun _ _ _ _ h ↦ (Prod.mk.inj (e.injective h)).1)
        (fun k hk ↦ by
          have hj : (e.symm k).2 = j := (Finset.mem_filter.mp hk).2
          refine ⟨(e.symm k).1, Finset.mem_univ _, e.symm.injective ?_⟩
          rw [e.symm_apply_apply]; exact Prod.ext rfl hj.symm)
        (fun _ _ ↦ rfl)).symm.trans ?_
      have h1 : (∑ x : Fin c.len,
          ((cd.mult (e (x, j)) : ℕ) : ℝ) * cd.val (e (x, j))) =
          ∑ x : Fin c.len, ((c.mult x : ℝ) * c.val x) * ((d.mult j : ℝ) * d.val j) :=
        Finset.sum_congr rfl fun x _ ↦ by
          dsimp only [cd]; simp only [e.symm_apply_apply, Nat.cast_mul]; ring
      rw [h1, ← Finset.sum_mul, c.sum_eq, one_mul]
    dvd_mult k := dvd_mul_left _ _ }⟩⟩

/-- **Lemma 5.2 (`\label{lem:ringlike-densityproperty}`)**:
If `μ` is a good Borel probability measure on `2^ℕ` whose clopen values set `clopenValuesSet μ` is
ring-like, then `\mathrm{Homeo}(2^{\mathbb{N}}, \mu)` has the Rokhlin property. -/
theorem hasRokhlinProperty_of_isRingLike {μ : ProbabilityMeasure CantorSpace}
    (hgood : IsGoodMeasure μ) (hV : IsRingLike (clopenValuesSet μ)) :
    HasRokhlinProperty (MeasurePreservingHomeo μ) := by
  have hmax := ((isGoodMeasure_iff_maximal_and_ultrahomogeneous hgood.1).mpr hgood).1
  exact (isDirectedCat_balancedPartMatrix_iff_hasRokhlinProperty hV.1 hgood rfl).mp
    (isDirectedCat_balancedPartMatrix_of_cycle hV.1 hgood.1 hmax rfl
      ((isDirectedCat_cyclePartMatrix_iff_cycleTuple_one hV.1 hmax rfl).mpr
        (isDirectedCat_cycleTuple_one_of_isRingLike hV)))

end Lemma52

/-! ### 5. Lemma 5.4 and Corollaries 5.5–5.6: Divisibility and Module-Like Values -/

section Lemma53AndCorollaries

private lemma isGroupLike_eq_Icc_inter_closure {V : Set ℝ} (hV : IsGroupLike V) :
    V = Icc 0 1 ∩ (AddSubgroup.closure V : Set ℝ) := by
  obtain ⟨G, hVG⟩ := hV.2.2.2.2.2; ext x; simp only [mem_inter_iff]
  refine ⟨fun hx ↦ ⟨hV.subset_Icc hx, AddSubgroup.subset_closure hx⟩, fun ⟨hxI, hxcl⟩ ↦ ?_⟩
  rw [hVG]; exact ⟨hxI, (AddSubgroup.closure_le (K := G)).mpr (fun _ hy ↦ (hVG ▸ hy).2) hxcl⟩

private lemma one_div_den_mem_of_rat_mem {V : Set ℝ} (hV : IsGroupLike V)
    {q : ℚ} (hqV : (q : ℝ) ∈ V) : (1 : ℝ) / (q.den : ℝ) ∈ V := by
  let a : ℕ := q.num.natAbs; let d : ℕ := q.den
  have ha_int : (a : ℤ) = q.num :=
    Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (by exact_mod_cast hV.nonneg hqV))
  have hq_cast : (q : ℝ) = (a : ℝ) / (d : ℝ) := by rw [Rat.cast_def, ← ha_int]; simp [a, d]
  have hbez := Nat.gcd_eq_gcd_ab a d; rw [q.reduced, Nat.cast_one] at hbez
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hcomb : (1 : ℝ) / (d : ℝ) = (Nat.gcdA a d) • (q : ℝ) + (Nat.gcdB a d) • (1 : ℝ) := by
    have hbezR : (1 : ℝ) = (a : ℝ) * (Nat.gcdA a d : ℝ) + (d : ℝ) * (Nat.gcdB a d : ℝ) := by
      exact_mod_cast hbez
    simp only [zsmul_eq_mul]; rw [hq_cast]; field_simp [hd_ne]; linarith
  rw [isGroupLike_eq_Icc_inter_closure hV]
  refine ⟨⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast q.pos) (by positivity)⟩, ?_⟩
  rw [hcomb]; exact (AddSubgroup.closure V).add_mem
    ((AddSubgroup.closure V).zsmul_mem (AddSubgroup.subset_closure hqV) _)
    ((AddSubgroup.closure V).zsmul_mem (AddSubgroup.subset_closure hV.one_mem) _)

/-- Algebraic core of Lemma 5.4: if `V` is group-like, `CycleTuple V 1` is directed, and
`1 / n ∈ V` for `n > 0`, then `v / n ∈ V` for every `v ∈ V`. -/
theorem div_nat_mem_of_isDirectedCat_cycleTuple_one {V : Set ℝ} (hV : IsGroupLike V)
    (hdir : IsDirectedCat (CycleTuple V 1)) {n : ℕ} (hn : 0 < n)
    (h1n : (1 : ℝ) / (n : ℝ) ∈ V) {v : ℝ} (hv : v ∈ V) : v / (n : ℝ) ∈ V := by
  rcases eq_or_lt_of_le (hV.nonneg hv) with rfl | hv_pos
  · simpa using hV.zero_mem
  · rcases eq_or_lt_of_le (hV.le_one hv) with rfl | hv_lt1
    · exact h1n
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have h1n_sum : (n : ℝ) * ((1 : ℝ) / (n : ℝ)) = 1 := mul_one_div_cancel hn_ne
      obtain ⟨c, ⟨φ⟩, ⟨ψ⟩⟩ := hdir
        (h1n_sum ▸ CycleTuple.single h1n (div_pos zero_lt_one hn_pos) n hn)
        ((add_sub_cancel v 1) ▸ CycleTuple.two hv hv_pos (hV.one_sub_mem hv) (sub_pos.mpr hv_lt1))
      have hdvd_n : ∀ i : Fin c.len, n ∣ c.mult i := fun i ↦ by
        have hrec : ∀ (s : ℝ) (hs : s = 1) (u : CycleTuple V s)
            (φ₀ : c ⟶ (hs ▸ u : CycleTuple V 1)),
            (∀ j : Fin u.len, u.mult j = n) → n ∣ c.mult i := by
          rintro _ rfl u φ₀ hu; have hd := φ₀.dvd_mult i; rwa [hu (φ₀.toFun i)] at hd
        exact hrec _ h1n_sum _ φ (fun _ ↦ rfl)
      have hex_F : ∃ F : Finset (Fin c.len), (∑ i ∈ F, (c.mult i : ℝ) * c.val i) = v := by
        have hrec : ∀ (s : ℝ) (hs : s = 1) (u : CycleTuple V s)
            (ψ₀ : c ⟶ (hs ▸ u : CycleTuple V 1)) (j₀ : Fin u.len),
            u.val j₀ = v → u.mult j₀ = 1 →
            ∃ F : Finset (Fin c.len), (∑ i ∈ F, (c.mult i : ℝ) * c.val i) = v := by
          rintro _ rfl u ψ₀ j₀ hval hmult
          refine ⟨Finset.univ.filter (fun i : Fin c.len ↦ ψ₀.toFun i = j₀), ?_⟩
          have h1 := ψ₀.sum_fiber_eq j₀; rw [hmult, hval, Nat.cast_one, one_mul] at h1; exact h1
        exact hrec _ (add_sub_cancel v 1) _ ψ ⟨0, Nat.zero_lt_two⟩ rfl rfl
      obtain ⟨F, hF⟩ := hex_F
      have hvn_eq : v / (n : ℝ) = ∑ i ∈ F, ((c.mult i / n : ℕ) : ℝ) * c.val i := by
        rw [Finset.sum_congr rfl (fun i _ ↦ by
          rw [Nat.cast_div (hdvd_n i) hn_ne, div_mul_eq_mul_div]), ← Finset.sum_div, hF]
      have hvn_le1 : v / (n : ℝ) ≤ 1 :=
        (div_le_one hn_pos).mpr ((hV.le_one hv).trans (by exact_mod_cast hn))
      rw [hvn_eq] at hvn_le1 ⊢
      have hsum_mem : ∀ S : Finset (Fin c.len),
          (∑ i ∈ S, ((c.mult i / n : ℕ) : ℝ) * c.val i) ≤ 1 →
          (∑ i ∈ S, ((c.mult i / n : ℕ) : ℝ) * c.val i) ∈ V := by
        intro S; induction S using Finset.induction_on with
        | empty => intro _; simpa using hV.zero_mem
        | @insert a S haS ih =>
          intro hle; rw [Finset.sum_insert haS] at hle ⊢
          have h0_S : 0 ≤ ∑ i ∈ S, ((c.mult i / n : ℕ) : ℝ) * c.val i :=
            Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (c.val_pos i).le
          have h0_a : 0 ≤ ((c.mult a / n : ℕ) : ℝ) * c.val a :=
            mul_nonneg (Nat.cast_nonneg _) (c.val_pos a).le
          exact hV.add_mem_of_le_one
            (hV.nsmul_mem_of_le_one (c.val_mem a) (by linarith)) (ih (by linarith)) hle
      exact hsum_mem F hvn_le1

/-- **Lemma 5.4 (`\label{lem:density-divisibility}`)**:
Let `μ` be a good measure such that `\mathrm{Homeo}(2^{\mathbb{N}}, \mu)` has the Rokhlin
property. If `n > 0` satisfies `1 / n ∈ clopenValuesSet μ`, then `v / n ∈ clopenValuesSet μ` for
every `v ∈ clopenValuesSet μ`. -/
theorem div_nat_mem_of_hasRokhlinProperty {μ : ProbabilityMeasure CantorSpace}
    (hgood : IsGoodMeasure μ) (hrok : HasRokhlinProperty (MeasurePreservingHomeo μ))
    {n : ℕ} (hn : 0 < n) (h1n : (1 : ℝ) / (n : ℝ) ∈ clopenValuesSet μ)
    {v : ℝ} (hv : v ∈ clopenValuesSet μ) : v / (n : ℝ) ∈ clopenValuesSet μ := by
  have hV := isGroupLike_clopenValuesSet hgood
  have hmax := ((isGoodMeasure_iff_maximal_and_ultrahomogeneous hgood.1).mpr hgood).1
  have hdirM := (isDirectedCat_balancedPartMatrix_iff_hasRokhlinProperty hV hgood rfl).mpr hrok
  have hcof := isCofinalSubcat_isCyclePartMatrix hV hgood.1 hmax rfl
  have hdirC : IsDirectedCat
      (ObjectProperty.FullSubcategory (C := BalancedPartMatrix (clopenValuesSet μ) μ)
        IsCyclePartMatrix) := fun A B ↦ by
    obtain ⟨C, hC, ⟨pA⟩, ⟨pB⟩⟩ :=
      (hcof.isDirectedCat_iff.mp hdirM) A.obj A.property B.obj B.property
    exact ⟨⟨C, hC⟩, ⟨⟨pA⟩⟩, ⟨⟨pB⟩⟩⟩
  exact div_nat_mem_of_isDirectedCat_cycleTuple_one hV
    ((isDirectedCat_cyclePartMatrix_iff_cycleTuple_one hV hmax rfl).mp hdirC) hn h1n hv

/-- The set `Q = { n ∈ ℕ | 0 < n ∧ 1 / n ∈ V }` of positive denominators whose reciprocals
belong to `V`. -/
def unitRecipDenoms (V : Set ℝ) : Set ℕ := { n : ℕ | 0 < n ∧ (1 : ℝ) / (n : ℝ) ∈ V }

theorem unitRecipDenoms_one_mem {V : Set ℝ} (hV : IsGroupLike V) : 1 ∈ unitRecipDenoms V :=
  ⟨zero_lt_one, by simpa using hV.one_mem⟩

theorem unitRecipDenoms_mul_mem {μ : ProbabilityMeasure CantorSpace}
    (hgood : IsGoodMeasure μ) (hrok : HasRokhlinProperty (MeasurePreservingHomeo μ))
    {n m : ℕ} (hn : n ∈ unitRecipDenoms (clopenValuesSet μ))
    (hm : m ∈ unitRecipDenoms (clopenValuesSet μ)) :
    n * m ∈ unitRecipDenoms (clopenValuesSet μ) := by
  refine ⟨Nat.mul_pos hn.1 hm.1, ?_⟩
  have hdiv := div_nat_mem_of_hasRokhlinProperty hgood hrok hn.1 hn.2 hm.2
  rwa [show ((1 : ℝ) / (m : ℝ)) / (n : ℝ) = (1 : ℝ) / ((n * m : ℕ) : ℝ) by
    push_cast; rw [div_div, mul_comm]] at hdiv

theorem unitRecipDenoms_dvd_mem {V : Set ℝ} (hV : IsGroupLike V)
    {m d : ℕ} (hm : m ∈ unitRecipDenoms V) (hd_pos : 0 < d) (hd_dvd : d ∣ m) :
    d ∈ unitRecipDenoms V := by
  refine ⟨hd_pos, ?_⟩; obtain ⟨k, rfl⟩ := hd_dvd
  have hk_pos : 0 < k := Nat.pos_of_mul_pos_left hm.1
  have heq : (k : ℝ) * ((1 : ℝ) / ((d * k : ℕ) : ℝ)) = (1 : ℝ) / (d : ℝ) := by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    push_cast; field_simp [hd_ne, hk_ne]
  rw [← heq]; refine hV.nsmul_mem_of_le_one hm.2 ?_
  rw [heq]; exact div_le_one_of_le₀ (by exact_mod_cast hd_pos) (by positivity)

private lemma closure_div_mem_of_hasRokhlinProperty {μ : ProbabilityMeasure CantorSpace}
    (hgood : IsGoodMeasure μ) (hrok : HasRokhlinProperty (MeasurePreservingHomeo μ))
    {g : ℝ} (hg : g ∈ AddSubgroup.closure (clopenValuesSet μ))
    {n : ℕ} (hn : 0 < n) (h1n : (1 : ℝ) / (n : ℝ) ∈ clopenValuesSet μ) :
    g / (n : ℝ) ∈ AddSubgroup.closure (clopenValuesSet μ) := by
  induction hg using AddSubgroup.closure_induction with
  | mem u hu =>
    exact AddSubgroup.subset_closure (div_nat_mem_of_hasRokhlinProperty hgood hrok hn h1n hu)
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [add_div]; exact (AddSubgroup.closure _).add_mem ih₁ ih₂
  | neg _ _ ih => rw [neg_div]; exact (AddSubgroup.closure _).neg_mem ih

/-- **Corollary 5.5**: Let `V` be group-like and `μ` a good measure with `clopenValuesSet μ = V`.
If `\mathrm{Homeo}(2^{\mathbb{N}}, \mu)` has the Rokhlin property, then either `V ∩ ℚ = {0, 1}`
or `V = [0, 1] ∩ M` where `M` is a module over a dense subring `R ⊆ ℚ`. -/
theorem eq_zero_one_or_isModuleLike_of_hasRokhlinProperty {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace} (hgood : IsGoodMeasure μ)
    (hVμ : clopenValuesSet μ = V) (hrok : HasRokhlinProperty (MeasurePreservingHomeo μ)) :
    V ∩ Set.range (Rat.cast : ℚ → ℝ) = {0, 1} ∨
      ∃ (R : Subring ℚ) (M : Submodule R ℝ),
        DenseRange (fun x : R ↦ ((x : ℚ) : ℝ)) ∧ V = Icc 0 1 ∩ (M : Set ℝ) := by
  classical
  by_cases hrat : V ∩ Set.range (Rat.cast : ℚ → ℝ) = {0, 1}
  · exact Or.inl hrat
  · right; have hex_q : ∃ q : ℚ, (q : ℝ) ∈ V ∧ q ≠ 0 ∧ q ≠ 1 := by
      by_contra hnone; push Not at hnone; apply hrat; ext x
      simp only [mem_inter_iff, mem_range, mem_insert_iff, mem_singleton_iff]
      refine ⟨?_, fun h ↦ h.elim (fun h0 ↦ ⟨h0 ▸ hV.zero_mem, 0, by simp [h0]⟩)
        (fun h1 ↦ ⟨h1 ▸ hV.one_mem, 1, by simp [h1]⟩)⟩
      rintro ⟨hxV, q, rfl⟩; by_cases hq0 : q = 0
      · left; simp [hq0]
      · right; simp [hnone q hxV hq0]
    obtain ⟨q, hqV, hq0, hq1⟩ := hex_q
    have hq_nonneg : (0 : ℚ) ≤ q := by exact_mod_cast hV.nonneg hqV
    have hq_lt1 : q < 1 := lt_of_le_of_ne (by exact_mod_cast hV.le_one hqV) hq1
    let b : ℕ := q.den; have hb_gt1 : 1 < b := by
      by_contra hle1; have hb1 : b = 1 := by have := q.pos; omega
      have hnum_lt : q.num < (b : ℤ) := by
        have h1 : (q.num : ℚ) / (q.den : ℚ) < 1 := by rwa [Rat.num_div_den]
        exact_mod_cast (div_lt_one (by exact_mod_cast q.pos)).mp h1
      have := Rat.num_nonneg.mpr hq_nonneg; exact hq0 (Rat.num_eq_zero.mp (by omega))
    let G₀ : AddSubgroup ℝ := AddSubgroup.closure V; let Q := unitRecipDenoms V
    have hbQ : b ∈ Q := ⟨q.pos, one_div_den_mem_of_rat_mem hV hqV⟩
    have h1Q : 1 ∈ Q := unitRecipDenoms_one_mem hV
    have hmulQ : ∀ {n m : ℕ}, n ∈ Q → m ∈ Q → n * m ∈ Q := fun {n m} hn hm ↦ by
      have hn' : n ∈ unitRecipDenoms (clopenValuesSet μ) := by rwa [hVμ]
      have hm' : m ∈ unitRecipDenoms (clopenValuesSet μ) := by rwa [hVμ]
      have hnm := unitRecipDenoms_mul_mem hgood hrok hn' hm'; rwa [hVμ] at hnm
    have hpowQ : ∀ k : ℕ, b ^ k ∈ Q := fun k ↦ by
      induction k with | zero => simpa using h1Q | succ k ih => rw [pow_succ]; exact hmulQ ih hbQ
    let R : Subring ℚ :=
      { carrier := { x : ℚ | ∃ (z : ℤ) (n : ℕ), n ∈ Q ∧ x = (z : ℚ) / (n : ℚ) }
        mul_mem' := by
          rintro _ _ ⟨z₁, n₁, hn₁, rfl⟩ ⟨z₂, n₂, hn₂, rfl⟩
          refine ⟨z₁ * z₂, n₁ * n₂, hmulQ hn₁ hn₂, ?_⟩; push_cast; ring
        one_mem' := ⟨1, 1, h1Q, by simp⟩
        zero_mem' := ⟨0, 1, h1Q, by simp⟩
        add_mem' := by
          rintro _ _ ⟨z₁, n₁, hn₁, rfl⟩ ⟨z₂, n₂, hn₂, rfl⟩
          refine ⟨z₁ * (n₂ : ℤ) + z₂ * (n₁ : ℤ), n₁ * n₂, hmulQ hn₁ hn₂, ?_⟩
          have h1 : (n₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.1.ne'
          have h2 : (n₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn₂.1.ne'
          push_cast; field_simp [h1, h2]
        neg_mem' := by rintro _ ⟨z, n, hn, rfl⟩; refine ⟨-z, n, hn, ?_⟩; push_cast; ring }
    let M : Submodule R ℝ :=
      { carrier := (G₀ : Set ℝ), add_mem' := G₀.add_mem, zero_mem' := G₀.zero_mem
        smul_mem' := by
          rintro ⟨x, z, n, hn, rfl⟩ g hg; change (((z : ℚ) / (n : ℚ) : ℚ) : ℝ) * g ∈ G₀
          rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_mul_eq_mul_div, mul_div_assoc,
            show (z : ℝ) * (g / (n : ℝ)) = z • (g / (n : ℝ)) by simp [zsmul_eq_mul]]
          have hg' : g ∈ AddSubgroup.closure (clopenValuesSet μ) := by rwa [hVμ]
          have hdiv := closure_div_mem_of_hasRokhlinProperty hgood hrok hg' hn.1 (hVμ.symm ▸ hn.2)
          rw [hVμ] at hdiv; exact G₀.zsmul_mem hdiv z }
    have hdense : DenseRange (fun x : R ↦ ((x : ℚ) : ℝ)) := by
      rw [Metric.denseRange_iff]; intro y ε hε; obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      have hb_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (by omega)) k
      let z : ℤ := ⌊y * (b : ℝ) ^ k⌋
      refine ⟨⟨(z : ℚ) / ((b ^ k : ℕ) : ℚ), ⟨z, b ^ k, hpowQ k, rfl⟩⟩, ?_⟩
      simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Real.dist_eq]
      have hdiff1 : 0 ≤ y - (z : ℝ) / ((b ^ k : ℕ) : ℝ) := by
        push_cast; rw [sub_nonneg, div_le_iff₀ hb_pos]; exact Int.floor_le _
      have hdiff2 : y - (z : ℝ) / ((b ^ k : ℕ) : ℝ) < 1 / (b : ℝ) ^ k := by
        push_cast; rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hb_pos]
        linarith [Int.lt_floor_add_one (y * (b : ℝ) ^ k)]
      rw [abs_of_nonneg hdiff1]
      have hkb : (k : ℝ) ≤ (b : ℝ) ^ k := by exact_mod_cast (Nat.lt_pow_self hb_gt1).le
      have h1bk : 1 / (b : ℝ) ^ k < ε := by
        rw [div_lt_iff₀ hb_pos]; have := (div_lt_iff₀ hε).mp hk; nlinarith
      exact hdiff2.trans h1bk
    exact ⟨R, M, hdense, isGroupLike_eq_Icc_inter_closure hV⟩

/-- **Corollary 5.6**: If `V` is a group-like set containing `ℚ ∩ [0, 1]` that is not `ℚ`-like,
then for any good measure `μ` with `clopenValuesSet μ = V`, `\mathrm{Homeo}(2^{\mathbb{N}}, \mu)`
does not have the Rokhlin property. -/
theorem not_hasRokhlinProperty_of_rat_subset_not_isQLike {V : Set ℝ} (hV : IsGroupLike V)
    (hQsub : Icc (0 : ℝ) 1 ∩ Set.range (Rat.cast : ℚ → ℝ) ⊆ V) (hnotQ : ¬ IsQLike V)
    {μ : ProbabilityMeasure CantorSpace} (hgood : IsGoodMeasure μ)
    (hVμ : clopenValuesSet μ = V) : ¬ HasRokhlinProperty (MeasurePreservingHomeo μ) := by
  intro hrok; let G₀ : AddSubgroup ℝ := AddSubgroup.closure V
  have h1n_mem : ∀ n : ℕ, 0 < n → (1 : ℝ) / (n : ℝ) ∈ V := fun n hn ↦ hQsub
    ⟨⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)⟩,
      ⟨((n : ℚ))⁻¹, by simp⟩⟩
  let W : Submodule ℚ ℝ :=
    { carrier := (G₀ : Set ℝ), add_mem' := G₀.add_mem, zero_mem' := G₀.zero_mem
      smul_mem' := by
        intro q g hg; rw [Rat.smul_def, Rat.cast_def, div_mul_eq_mul_div, mul_div_assoc,
          show (q.num : ℝ) * (g / (q.den : ℝ)) = q.num • (g / (q.den : ℝ)) by simp [zsmul_eq_mul]]
        have hg' : g ∈ AddSubgroup.closure (clopenValuesSet μ) := by rwa [hVμ]
        have hdiv := closure_div_mem_of_hasRokhlinProperty hgood hrok hg' q.pos
          (hVμ.symm ▸ h1n_mem q.den q.pos)
        rw [hVμ] at hdiv; exact G₀.zsmul_mem hdiv q.num }
  exact hnotQ ⟨hV, W, isGroupLike_eq_Icc_inter_closure hV⟩

end Lemma53AndCorollaries

/-! ### 6. Theorem 5.7 (Theorem B) and Corollary 5.8: Rational-Valued Good Measures -/

section Theorem56AndCorollary57

private lemma exists_pow_mul_not_dvd {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hpd : p ∣ d) :
    ∃ (e r : ℕ), 1 ≤ e ∧ 0 < r ∧ ¬ p ∣ r ∧ d = p ^ e * r := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    obtain ⟨k, rfl⟩ := hpd; have hk : 0 < k := Nat.pos_of_mul_pos_left hd
    by_cases hpk : p ∣ k
    · obtain ⟨e, r, he, hr, hnd, hk_eq⟩ := ih k (lt_mul_of_one_lt_left hk hp.one_lt) hk hpk
      exact ⟨e + 1, r, by omega, hr, hnd, by rw [hk_eq, pow_succ', mul_assoc]⟩
    · exact ⟨1, k, le_rfl, hk, hpk, by simp⟩

private lemma prime_recip_powers_iff_isRingLike {V : Set ℝ} (hV : IsGroupLike V)
    (hV_rat : V ⊆ Set.range (Rat.cast : ℚ → ℝ)) :
    IsRingLike V ↔
      ∀ p : ℕ, p.Prime → (1 : ℝ) / (p : ℝ) ∈ V → ∀ n : ℕ, (1 : ℝ) / (p : ℝ) ^ n ∈ V := by
  refine ⟨fun hring p _ hp1 n ↦ ?_, fun hpow ↦ ?_⟩
  · induction n with
    | zero => simpa using hV.one_mem
    | succ n ih =>
      rw [show (1 : ℝ) / (p : ℝ) ^ (n + 1) = ((1 : ℝ) / (p : ℝ) ^ n) * ((1 : ℝ) / (p : ℝ)) by
        rw [pow_succ]; ring]
      exact hring.mul_mem ih hp1
  · let P : Set ℕ := { p : ℕ | p.Prime ∧ (1 : ℝ) / (p : ℝ) ∈ V }
    let G₀ : AddSubgroup ℝ := AddSubgroup.closure V
    have hd_rec : ∀ d : ℕ, 0 < d → (∀ p : ℕ, p.Prime → p ∣ d → p ∈ P) → (1 : ℝ) / (d : ℝ) ∈ V := by
      intro d; induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro hd_pos hd_primes
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with rfl | hd_gt1
        · simpa using hV.one_mem
        · let p := d.minFac; have hp : p.Prime := Nat.minFac_prime (by omega)
          have hpd : p ∣ d := Nat.minFac_dvd d
          obtain ⟨e, r, he, hr_pos, hndvd, hd_eq⟩ := exists_pow_mul_not_dvd hd_pos hp hpd
          have hr1 : (1 : ℝ) / (r : ℝ) ∈ V := ih r
            (hd_eq ▸ lt_mul_of_one_lt_left hr_pos (one_lt_pow₀ hp.one_lt (by omega))) hr_pos
            (fun q hq hqr ↦ hd_primes q hq (hd_eq ▸ dvd_mul_of_dvd_right hqr _))
          have hpe1 : (1 : ℝ) / (p : ℝ) ^ e ∈ V := hpow p hp (hd_primes p hp hpd).2 e
          have hbez := Nat.gcd_eq_gcd_ab (p ^ e) r
          rw [(hp.coprime_iff_not_dvd.mpr hndvd).pow_left e, Nat.cast_one] at hbez
          have hpe_ne : ((p : ℝ) ^ e) ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero)
          have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
          have hcomb : (1 : ℝ) / ((p ^ e * r : ℕ) : ℝ) =
              (Nat.gcdA (p ^ e) r) • ((1 : ℝ) / (r : ℝ)) +
                (Nat.gcdB (p ^ e) r) • ((1 : ℝ) / (p : ℝ) ^ e) := by
            have hbezR : (1 : ℝ) = ((p : ℝ) ^ e) * (Nat.gcdA (p ^ e) r : ℝ) +
                (r : ℝ) * (Nat.gcdB (p ^ e) r : ℝ) := by exact_mod_cast hbez
            simp only [zsmul_eq_mul]; push_cast; field_simp [hpe_ne, hr_ne]; linarith
          rw [hd_eq, isGroupLike_eq_Icc_inter_closure hV]
          refine ⟨⟨by positivity,
            div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ p ^ e * r)) (by positivity)⟩, ?_⟩
          rw [hcomb]; exact G₀.add_mem (G₀.zsmul_mem (AddSubgroup.subset_closure hr1) _)
            (G₀.zsmul_mem (AddSubgroup.subset_closure hpe1) _)
    let R : Subring ℝ :=
      { carrier := { x : ℝ | ∃ (z : ℤ) (d : ℕ), 0 < d ∧
          (∀ p : ℕ, p.Prime → p ∣ d → p ∈ P) ∧ x = (z : ℝ) / (d : ℝ) }
        mul_mem' := by
          rintro _ _ ⟨z₁, d₁, hd₁, hp₁, rfl⟩ ⟨z₂, d₂, hd₂, hp₂, rfl⟩
          refine ⟨z₁ * z₂, d₁ * d₂, Nat.mul_pos hd₁ hd₂, fun p hp hpd ↦ ?_, by push_cast; ring⟩
          rcases hp.dvd_mul.mp hpd with h1 | h2; exacts [hp₁ p hp h1, hp₂ p hp h2]
        one_mem' := ⟨1, 1, zero_lt_one, fun _ hp hp1 ↦ absurd hp1 hp.not_dvd_one, by simp⟩
        zero_mem' := ⟨0, 1, zero_lt_one, fun _ hp hp1 ↦ absurd hp1 hp.not_dvd_one, by simp⟩
        add_mem' := by
          rintro _ _ ⟨z₁, d₁, hd₁, hp₁, rfl⟩ ⟨z₂, d₂, hd₂, hp₂, rfl⟩
          refine ⟨z₁ * (d₂ : ℤ) + z₂ * (d₁ : ℤ), d₁ * d₂, Nat.mul_pos hd₁ hd₂,
            fun p hp hpd ↦ ?_, ?_⟩
          · rcases hp.dvd_mul.mp hpd with h1 | h2; exacts [hp₁ p hp h1, hp₂ p hp h2]
          · have h1 : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
            have h2 : (d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂.ne'; push_cast; field_simp [h1, h2]
        neg_mem' := by rintro _ ⟨z, d, hd, hpd, rfl⟩; refine ⟨-z, d, hd, hpd, ?_⟩; push_cast; ring }
    refine ⟨hV, R, ext fun x ↦ ?_⟩; simp only [mem_inter_iff, mem_Icc, SetLike.mem_coe]
    refine ⟨fun hxV ↦ ⟨hV.subset_Icc hxV, ?_⟩, fun ⟨⟨hx0, hx1⟩, z, d, hd, hpd, hx_eq⟩ ↦ ?_⟩
    · obtain ⟨q, rfl⟩ := hV_rat hxV; have h1d := one_div_den_mem_of_rat_mem hV hxV
      exact ⟨q.num, q.den, q.pos,
        fun p hp hpd ↦ ⟨hp, (unitRecipDenoms_dvd_mem hV ⟨q.pos, h1d⟩ hp.pos hpd).2⟩,
        Rat.cast_def q⟩
    · subst hx_eq; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hz_nonneg : 0 ≤ z := by
        exact_mod_cast ((div_nonneg_iff.mp hx0).resolve_right (fun h ↦ not_lt_of_ge h.2 hd_pos)).1
      let m : ℕ := z.toNat; have hm_int : (m : ℤ) = z := Int.toNat_of_nonneg hz_nonneg
      have hx_nsmul : (z : ℝ) / (d : ℝ) = (m : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
        rw [← hm_int, Int.cast_natCast, mul_one_div]
      rw [hx_nsmul] at hx1 ⊢; exact hV.nsmul_mem_of_le_one (hd_rec d hd hpd) hx1

/-- **Theorem 5.7 / Theorem B (`\label{thm:Q-ring}`)**:
Let `μ` be a good Borel probability measure on `2^ℕ` with `clopenValuesSet μ ⊆ ℚ`. Then the
following are equivalent:
1. `\mathrm{Homeo}(2^{\mathbb{N}}, \mu)` has the strong Rokhlin property.
2. `\mathrm{Homeo}(2^{\mathbb{N}}, \mu)` has the Rokhlin property.
3. `clopenValuesSet μ` is ring-like. -/
theorem hasStrongRokhlinProperty_tfae_of_subset_rat {μ : ProbabilityMeasure CantorSpace}
    (hgood : IsGoodMeasure μ) (hV_rat : clopenValuesSet μ ⊆ Set.range (Rat.cast : ℚ → ℝ)) :
    [HasStrongRokhlinProperty (MeasurePreservingHomeo μ),
     HasRokhlinProperty (MeasurePreservingHomeo μ),
     IsRingLike (clopenValuesSet μ)].TFAE := by
  have hV := isGroupLike_clopenValuesSet hgood
  have hmax := ((isGoodMeasure_iff_maximal_and_ultrahomogeneous hgood.1).mpr hgood).1
  tfae_have 1 → 2 := fun ⟨g, _, hdense⟩ ↦ ⟨g, hdense⟩
  tfae_have 2 → 3 := fun hrok ↦
    (prime_recip_powers_iff_isRingLike hV hV_rat).mpr fun p hp hp1 n ↦ by
      induction n with
      | zero => simpa using hV.one_mem
      | succ n ih =>
        rw [show (1 : ℝ) / (p : ℝ) ^ (n + 1) = ((1 : ℝ) / (p : ℝ) ^ n) / (p : ℝ) by
          rw [pow_succ, div_div]]
        exact div_nat_mem_of_hasRokhlinProperty hgood hrok hp.pos hp1 ih
  tfae_have 3 → 1 := fun hring ↦ by
    have hdirM := isDirectedCat_balancedPartMatrix_of_cycle hV hgood.1 hmax rfl
      ((isDirectedCat_cyclePartMatrix_iff_cycleTuple_one hV hmax rfl).mpr
        (isDirectedCat_cycleTuple_one_of_isRingLike hring))
    have hcamC : HasCofinalAmalgamation
        (ObjectProperty.FullSubcategory (C := BalancedPartMatrix (clopenValuesSet μ) μ)
          IsCyclePartMatrix) := by
      refine (hasCofinalAmalgamation_cyclePartMatrix_iff hV hmax rfl).mpr ?_
      intro v hvV hv_pos; obtain ⟨x, rfl⟩ := hV_rat hvV
      have hx_pos : (0 : ℚ) < x := by exact_mod_cast hv_pos
      let a : ℕ := x.num.natAbs; let q : ℕ := x.den
      have ha_pos : 0 < a := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx_pos.ne')
      have hx_cast : (x : ℝ) = (a : ℝ) / (q : ℝ) := by
        rw [Rat.cast_def, ← Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx_pos.le)]; simp [a, q]
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr x.pos; have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
      have h1q : (1 : ℝ) / (q : ℝ) ∈ clopenValuesSet μ := one_div_den_mem_of_rat_mem hV hvV
      have hdir_1q : IsDirectedCat (CycleTuple (clopenValuesSet μ) ((1 : ℝ) / (q : ℝ))) := by
        refine (isDirectedCat_cycleTuple_scale_iff hq_pos
          (fun _ hx ↦ hV.nonneg hx) (fun _ hy ↦ hV.nonneg hy) ?_ ?_).mpr ?_
        · intro y hy hy_le; refine hV.nsmul_mem_of_le_one hy ?_
          have := mul_le_mul_of_nonneg_left hy_le hq_pos.le; rwa [mul_one_div_cancel hq_ne] at this
        · intro y hy _; rw [show y / (q : ℝ) = y * ((1 : ℝ) / (q : ℝ)) by ring]
          exact hring.mul_mem hy h1q
        · rw [mul_one_div_cancel hq_ne]; exact isDirectedCat_cycleTuple_one_of_isRingLike hring
      refine ⟨a, ha_pos, fun _ ↦ (1 : ℝ) / (q : ℝ),
        fun _ ↦ ⟨h1q, div_pos zero_lt_one hq_pos, hdir_1q⟩, ?_⟩
      simp [Finset.sum_const, nsmul_eq_mul, hx_cast, div_eq_mul_inv]
    exact hasStrongRokhlinProperty_of_isDirectedCat_and_hasWeakAmalgamation hV hgood rfl hdirM
      (hasWeakAmalgamation_balancedPartMatrix_of_cycle_cofinal hV hgood.1 hmax rfl hcamC)
  tfae_finish

/-- **Theorem 5.7 / Theorem B (`\label{thm:Q-ring}`)** in pairwise `↔` form. -/
theorem hasStrongRokhlinProperty_iff_hasRokhlinProperty_iff_isRingLike
    {μ : ProbabilityMeasure CantorSpace} (hgood : IsGoodMeasure μ)
    (hV_rat : clopenValuesSet μ ⊆ Set.range (Rat.cast : ℚ → ℝ)) :
    (HasStrongRokhlinProperty (MeasurePreservingHomeo μ) ↔
      HasRokhlinProperty (MeasurePreservingHomeo μ)) ∧
    (HasRokhlinProperty (MeasurePreservingHomeo μ) ↔ IsRingLike (clopenValuesSet μ)) :=
  have htfae := hasStrongRokhlinProperty_tfae_of_subset_rat hgood hV_rat
  ⟨htfae.out 1 2, htfae.out 2 3⟩

/-- For a subset `W ⊆ ℝ` and a prime `p`, the supremum `n^W_p ∈ ℕ ∪ {0, ∞}` (`WithTop ℕ`) of all
exponents `n : ℕ` such that `1 / p^n ∈ W`. -/
noncomputable def primeSupExp (W : Set ℝ) (p : ℕ) : WithTop ℕ :=
  sSup { x : WithTop ℕ | ∃ n : ℕ, x = (n : WithTop ℕ) ∧ (1 : ℝ) / (p : ℝ) ^ n ∈ W }

theorem primeSupExp_def (W : Set ℝ) (p : ℕ) :
    primeSupExp W p =
      sSup { x : WithTop ℕ | ∃ n : ℕ, x = (n : WithTop ℕ) ∧ (1 : ℝ) / (p : ℝ) ^ n ∈ W } := rfl

private lemma one_div_prime_pow_mem_add_int_iff {V : Set ℝ} (hV : IsGroupLike V) {p : ℕ}
    (hp : p.Prime) (n : ℕ) :
    (1 : ℝ) / (p : ℝ) ^ n ∈ V + Set.range (Int.cast : ℤ → ℝ) ↔ (1 : ℝ) / (p : ℝ) ^ n ∈ V := by
  refine ⟨?_, fun h ↦ ⟨(1 : ℝ) / (p : ℝ) ^ n, h, 0, ⟨0, by simp⟩, by simp⟩⟩
  rintro ⟨v, hvV, _, ⟨z, rfl⟩, hsum⟩; let G₀ := AddSubgroup.closure V
  rw [isGroupLike_eq_Icc_inter_closure hV]
  refine ⟨⟨by positivity,
    div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast hp.pos)) (by positivity)⟩, ?_⟩
  rw [← hsum, show (z : ℝ) = z • (1 : ℝ) by simp [zsmul_eq_mul]]
  exact G₀.add_mem (AddSubgroup.subset_closure hvV)
    (G₀.zsmul_mem (AddSubgroup.subset_closure hV.one_mem) z)

private lemma primeSupExp_mem_zero_top_iff {V : Set ℝ} (hV : IsGroupLike V) {p : ℕ}
    (hp : p.Prime) :
    primeSupExp (V + Set.range (Int.cast : ℤ → ℝ)) p ∈ ({0, ⊤} : Set (WithTop ℕ)) ↔
      ((1 : ℝ) / (p : ℝ) ∈ V → ∀ n : ℕ, (1 : ℝ) / (p : ℝ) ^ n ∈ V) := by
  let S : Set (WithTop ℕ) :=
    { x : WithTop ℕ | ∃ n : ℕ, x = (n : WithTop ℕ) ∧
      (1 : ℝ) / (p : ℝ) ^ n ∈ V + Set.range (Int.cast : ℤ → ℝ) }
  change sSup S ∈ ({0, ⊤} : Set (WithTop ℕ)) ↔ _
  have h0S : (0 : WithTop ℕ) ∈ S :=
    ⟨0, rfl, (one_div_prime_pow_mem_add_int_iff hV hp 0).mpr (by simpa using hV.one_mem)⟩
  have hdown : ∀ {m n : ℕ}, m ≤ n → (1 : ℝ) / (p : ℝ) ^ n ∈ V → (1 : ℝ) / (p : ℝ) ^ m ∈ V := by
    intro m n hmn hnV; have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have heq : (1 : ℝ) / (p : ℝ) ^ m = ((p ^ (n - m) : ℕ) : ℝ) * ((1 : ℝ) / (p : ℝ) ^ n) := by
      push_cast; rw [show (p : ℝ) ^ n = (p : ℝ) ^ (n - m) * (p : ℝ) ^ m by
        rw [← pow_add, Nat.sub_add_cancel hmn]]; field_simp [hp_ne]
    rw [heq]; refine hV.nsmul_mem_of_le_one hnV ?_
    rw [← heq]; exact div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast hp.pos)) (by positivity)
  refine ⟨fun hmem hp1 n ↦ ?_, fun hall ↦ ?_⟩
  · have h1_le : (1 : WithTop ℕ) ≤ sSup S :=
      le_sSup ⟨1, rfl, (one_div_prime_pow_mem_add_int_iff hV hp 1).mpr (by simpa using hp1)⟩
    have htop : sSup S = ⊤ := hmem.resolve_left fun h0 ↦ by
      rw [h0] at h1_le; exact not_le_of_gt (by decide : (0 : WithTop ℕ) < 1) h1_le
    by_contra hn_not
    have htop_not : (⊤ : WithTop ℕ) ∉ S := by rintro ⟨m, hm, _⟩; exact WithTop.coe_ne_top hm.symm
    have hbdd : BddAbove (WithTop.some ⁻¹' S) := ⟨n, fun m hm ↦ by
      rcases hm with ⟨k, hk, hkW⟩; obtain rfl := WithTop.coe_inj.mp hk
      by_contra hgt; push Not at hgt
      exact hn_not (hdown hgt.le ((one_div_prime_pow_mem_add_int_iff hV hp m).mp hkW))⟩
    rw [WithTop.sSup_eq htop_not hbdd] at htop; exact WithTop.coe_ne_top htop
  · by_cases hp1 : (1 : ℝ) / (p : ℝ) ∈ V
    · right; have huniv : WithTop.some ⁻¹' S = Set.univ := by
        ext n; simp only [mem_preimage, mem_univ, iff_true]
        exact ⟨n, rfl, (one_div_prime_pow_mem_add_int_iff hV hp n).mpr (hall hp1 n)⟩
      refine WithTop.sSup_of_not_bddAbove ?_; rw [huniv]
      exact not_bddAbove_iff.mpr fun N ↦ ⟨N + 1, mem_univ _, Nat.lt_succ_self N⟩
    · left; have hS_eq : S = {0} := by
        ext x; simp only [mem_singleton_iff]; refine ⟨?_, fun h ↦ h ▸ h0S⟩
        rintro ⟨n, rfl, hnW⟩; have hnV := (one_div_prime_pow_mem_add_int_iff hV hp n).mp hnW
        cases n with
        | zero => rfl
        | succ n =>
          exact absurd (by simpa using hdown (Nat.succ_le_succ (Nat.zero_le n)) hnV) hp1
      rw [hS_eq, sSup_singleton]

/-- **Corollary 5.8**: Let `μ` be a good measure on `2^ℕ` with `clopenValuesSet μ ⊆ ℚ`. Then
`\mathrm{Homeo}(2^{\mathbb{N}}, \mu)` has the strong Rokhlin property if and only if
`primeSupExp (clopenValuesSet μ + Set.range (Int.cast : ℤ → ℝ)) p ∈ {0, ⊤}` for every prime `p`. -/
theorem hasStrongRokhlinProperty_iff_primeSupExp {μ : ProbabilityMeasure CantorSpace}
    (hgood : IsGoodMeasure μ) (hV_rat : clopenValuesSet μ ⊆ Set.range (Rat.cast : ℚ → ℝ)) :
    HasStrongRokhlinProperty (MeasurePreservingHomeo μ) ↔
      ∀ p : ℕ, p.Prime →
        primeSupExp (clopenValuesSet μ + Set.range (Int.cast : ℤ → ℝ)) p ∈
          ({0, ⊤} : Set (WithTop ℕ)) := by
  have hV := isGroupLike_clopenValuesSet hgood
  have h13 := (hasStrongRokhlinProperty_tfae_of_subset_rat hgood hV_rat).out 1 3
  rw [h13, prime_recip_powers_iff_isRingLike hV hV_rat]
  exact ⟨fun h p hp ↦ (primeSupExp_mem_zero_top_iff hV hp).mpr (h p hp),
    fun h p hp ↦ (primeSupExp_mem_zero_top_iff hV hp).mp (h p hp)⟩

end Theorem56AndCorollary57

end Papers.arxiv_2501_17098
