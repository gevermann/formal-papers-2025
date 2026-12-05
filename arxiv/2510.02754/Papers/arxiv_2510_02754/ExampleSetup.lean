module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Xiao-Hui Li, Zhen Liang, Huo-Jun
   Ruan, "Box dimension of the graphs of recurrent fractal interpolation functions",
   arXiv:2510.02754, https://arxiv.org/abs/2510.02754. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02754.BoxDimMain

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Section 6 Example Setup and Errata Counterexamples

Constructs the concrete 6-subinterval generalized affine RFIF `exampleRFIF` from Section 6
(`L1809-L1827`) of `RFIF-JLLR-1002.tex`, establishes its SCC decomposition
$\Lambda_1 = \{1, 2, 3\}$ ($T_1 = 3$) and $\Lambda_2 = \{4, 5\}$ ($T_2 = 2$) (`0`-indexed),
exposes clean evaluation lemmas for downstream modules, and formalizes Case-1 source discrepancies
counterexamples (`L328`, `L349`, `L1821`).

## Main declarations

- `Papers.arxiv_2510_02754.ExampleRFIF.exampleRFIF`,
  `Papers.arxiv_2510_02754.ExampleRFIF.exampleRFIF_scc_decomposition`,
  `Papers.arxiv_2510_02754.ExampleRFIF.rOne`, `Papers.arxiv_2510_02754.ExampleRFIF.rTwo`
- `Papers.arxiv_2510_02754.ExampleRFIF.exampleRFIF_no_self_path_zero` (`L328`)
- `Papers.arxiv_2510_02754.ExampleRFIF.isolatedBoundaryRFIF`,
  `Papers.arxiv_2510_02754.ExampleRFIF.isolatedBoundaryRFIF_point_mem_diff` (`L349`)
- `Papers.arxiv_2510_02754.ExampleRFIF.exampleRFIF_S6_neg` (`L1821`)

## Source correspondence

- `RFIF-JLLR-1002.tex`:
  - Section 6 (`L1809-L1840`), plus Case-1 errata counterexamples (`L328`, `L349`, `L1821`).
-/

public section

namespace Papers.arxiv_2510_02754

open Filter Metric Set
open scoped ENNReal Matrix NNReal Topology

namespace ExampleRFIF

section AffineHelpers

private lemma bijOn_affine_of_endpoints {a b u₀ u₁ v₀ v₁ : ℝ} (ha : a ≠ 0)
    (hmap : (0 < a ∧ a * u₀ + b = v₀ ∧ a * u₁ + b = v₁) ∨
      (a < 0 ∧ a * u₀ + b = v₁ ∧ a * u₁ + b = v₀)) :
    BijOn (fun u ↦ a * u + b) (Icc u₀ u₁) (Icc v₀ v₁) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rcases hmap with ⟨hpos, rfl, rfl⟩ | ⟨hneg, rfl, rfl⟩
    · exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    · exact ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
  · intro u _ v _ huv; dsimp only at huv
    exact mul_left_cancel₀ ha (by linarith)
  · intro y hy
    refine ⟨(y - b) / a, ?_, by field_simp [ha]; ring⟩
    rcases hmap with ⟨hpos, rfl, rfl⟩ | ⟨hneg, rfl, rfl⟩
    · exact ⟨(le_div_iff₀ hpos).mpr (by linarith [hy.1]),
        (div_le_iff₀ hpos).mpr (by linarith [hy.2])⟩
    · exact ⟨(le_div_iff_of_neg hneg).mpr (by linarith [hy.2]),
        (div_le_iff_of_neg hneg).mpr (by linarith [hy.1])⟩

private lemma pair_image_eq_of_endpoints {f : ℝ × ℝ → ℝ × ℝ} {p₁ p₂ q₁ q₂ : ℝ × ℝ}
    (h : (f p₁ = q₁ ∧ f p₂ = q₂) ∨ (f p₁ = q₂ ∧ f p₂ = q₁)) :
    f '' ({p₁, p₂} : Set (ℝ × ℝ)) = {q₁, q₂} := by
  ext y
  simp only [mem_image, mem_insert_iff, mem_singleton_iff]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · rintro ⟨p, rfl | rfl, rfl⟩
      · exact Or.inl h1
      · exact Or.inr h2
    · rintro (rfl | rfl)
      · exact ⟨p₁, Or.inl rfl, h1⟩
      · exact ⟨p₂, Or.inr rfl, h2⟩
  · constructor
    · rintro ⟨p, rfl | rfl, rfl⟩
      · exact Or.inr h1
      · exact Or.inl h2
    · rintro (rfl | rfl)
      · exact ⟨p₂, Or.inr rfl, h2⟩
      · exact ⟨p₁, Or.inl rfl, h1⟩

private lemma boundedVariationOn_affine (c d u₀ u₁ : ℝ) :
    BoundedVariationOn (fun u ↦ c * u + d) (Icc u₀ u₁) := by
  rcases le_or_gt u₀ u₁ with hu | hu
  · rcases le_or_gt 0 c with hc | hc
    · have hm : MonotoneOn (fun u ↦ c * u + d) (Icc u₀ u₁) := fun x _ y _ hxy ↦ by
        dsimp only; gcongr
      have heq := hm.eVariationOn_eq (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu)
      rw [inter_self] at heq
      rw [BoundedVariationOn, heq]
      exact ENNReal.ofReal_ne_top
    · have hc' : 0 ≤ -c := by linarith
      have hm : MonotoneOn (fun u ↦ (-c) * u + (-d)) (Icc u₀ u₁) := fun x _ y _ hxy ↦ by
        dsimp only; gcongr
      have heq := hm.eVariationOn_eq (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu)
      rw [inter_self] at heq
      have hneg : eVariationOn (fun u ↦ c * u + d) (Icc u₀ u₁) =
          eVariationOn (fun u ↦ (-c) * u + (-d)) (Icc u₀ u₁) := by
        have hfn : (fun u ↦ (-c) * u + (-d)) = (fun u ↦ -(c * u + d)) := by ext u; ring
        rw [hfn]; simp only [eVariationOn, edist_neg_neg]
      rw [BoundedVariationOn, hneg, heq]
      exact ENNReal.ofReal_ne_top
  · rw [Icc_eq_empty_of_lt hu]; simp [BoundedVariationOn]

private lemma boundedVariationOn_const_fn (c : ℝ) (s : Set ℝ) :
    BoundedVariationOn (fun _ ↦ c) s := by
  rw [BoundedVariationOn, eVariationOn]
  simp [edist_self]

private lemma fin_val_ofNat_lt {n : ℕ} [NeZero n] (k : ℕ) (hk : k < n) :
    (OfNat.ofNat k : Fin n).1 = k := by
  change k % n = k
  exact Nat.mod_eq_of_lt hk

end AffineHelpers

section ExampleConstruction

/-- Uniform nodes $x_k = k / 6$ on $[0, 1]$. -/
noncomputable def exX (k : Fin 7) : ℝ := (k.1 : ℝ) / 6

/-- Interpolation ordinates: $y_5 = 0$ and $y_k = 1$ for $k \ne 5$ (`L1809`). -/
noncomputable def exY (k : Fin 7) : ℝ := if k.1 = 5 then 0 else 1

/-- Domain left endpoint indices $\ell = (2, 1, 1, 2, 4, 4)$. -/
def exL : Fin 6 → Fin 7 := ![2, 1, 1, 2, 4, 4]

/-- Domain right endpoint indices $r = (5, 4, 4, 5, 6, 6)$. -/
def exR : Fin 6 → Fin 7 := ![5, 4, 4, 5, 6, 6]

/-- Affine horizontal contraction slopes $a_n$ (`L1816-L1821`). -/
noncomputable def exA : Fin 6 → ℝ := ![1 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 2, -1 / 2]

/-- Affine horizontal shifts $b_n$ (`L1816-L1821`). -/
noncomputable def exB : Fin 6 → ℝ := ![-1 / 9, 1 / 9, 5 / 18, 7 / 18, 1 / 3, 4 / 3]

/-- Slopes of the affine vertical scaling functions $S_n$. -/
noncomputable def exSSlope : Fin 6 → ℝ := ![0, -2 / 5, -1 / 5, 3 / 5, 2 / 5, 0]

/-- Intercepts of the affine vertical scaling functions $S_n$. -/
noncomputable def exSConst : Fin 6 → ℝ := ![1 / 2, 49 / 60, 47 / 60, 2 / 5, 13 / 30, -1 / 2]

/-- Vertical scaling functions $S_n$ (`L1816-L1821`). -/
noncomputable def exS (n : Fin 6) (u : ℝ) : ℝ := exSSlope n * u + exSConst n

/-- Slopes of the affine offset functions $q_n$. -/
noncomputable def exQSlope : Fin 6 → ℝ := ![1, 2 / 5, 1 / 5, 6 / 5, -17 / 5, -3]

/-- Intercepts of the affine offset functions $q_n$. -/
noncomputable def exQConst : Fin 6 → ℝ := ![1 / 6, 11 / 60, 13 / 60, 0, 77 / 30, 7 / 2]

/-- Vertical offset functions $q_n$ (`L1816-L1821`). -/
noncomputable def exQ (n : Fin 6) (u : ℝ) : ℝ := exQSlope n * u + exQConst n

private lemma exX_strictMono : StrictMono exX :=
  fun _ _ hab ↦ div_lt_div_of_pos_right (by exact_mod_cast hab) (by norm_num)

private lemma exL_lt_exR (n : Fin 6) : exL n < exR n := by
  fin_cases n <;> decide

private lemma exL_bij (n : Fin 6) :
    BijOn (fun u ↦ exA n * u + exB n) (Icc (exX (exL n)) (exX (exR n)))
      (Icc (exX n.castSucc) (exX n.succ)) := by
  fin_cases n <;>
    refine bijOn_affine_of_endpoints (by norm_num [exA]) ?_ <;>
    [left; left; left; left; left; right] <;>
    norm_num [exA, exB, exX, exL, exR]

private lemma exW_interp (n : Fin 6) :
    (fun p : ℝ × ℝ ↦ (exA n * p.1 + exB n, exS n p.1 * p.2 + exQ n p.1)) ''
      {(exX (exL n), exY (exL n)), (exX (exR n), exY (exR n))} =
      {(exX n.castSucc, exY n.castSucc), (exX n.succ, exY n.succ)} := by
  fin_cases n <;>
    refine pair_image_eq_of_endpoints ?_ <;>
    [left; left; left; left; left; right] <;>
    simp only [Prod.mk.injEq, exA, exB, exS, exSSlope, exSConst, exQ, exQSlope, exQConst,
      exX, exY, exL, exR] <;>
    norm_num

private lemma ex_hA2 (n : Fin 6) :
    ContinuousOn (exS n) (Icc (exX (exL n)) (exX (exR n))) ∧
      BoundedVariationOn (exS n) (Icc (exX (exL n)) (exX (exR n))) ∧
      ∀ u ∈ Icc (exX (exL n)) (exX (exR n)), |exS n u| < 1 := by
  refine ⟨((continuous_const.mul continuous_id).add continuous_const).continuousOn,
    boundedVariationOn_affine _ _ _ _, fun u hu ↦ ?_⟩
  rw [exS]
  fin_cases n <;> simp only [exSSlope, exSConst, exX, exL, exR, mem_Icc] at hu ⊢ <;>
    norm_num at hu ⊢ <;> rw [abs_lt] <;> constructor <;> linarith

private lemma ex_hA3 (n : Fin 6) :
    ContinuousOn (exQ n) (Icc (exX (exL n)) (exX (exR n))) ∧
      BoundedVariationOn (exQ n) (Icc (exX (exL n)) (exX (exR n))) :=
  ⟨((continuous_const.mul continuous_id).add continuous_const).continuousOn,
    boundedVariationOn_affine _ _ _ _⟩

private noncomputable def exBaseData : RFIFData :=
  GenAffineRFIF.mkRFIFDataOfAffine 6 (by norm_num) exX exX_strictMono exY exL exR
    exL_lt_exR exA exB exS exQ exL_bij (fun n ↦ by fin_cases n <;> norm_num [exA])
    exW_interp (fun n ↦ ⟨(ex_hA2 n).1, (ex_hA2 n).2.2⟩) (fun n ↦ (ex_hA3 n).1)

private lemma exBaseData_N : exBaseData.N = 6 := by rfl

private lemma exBaseData_subinterval (j : Fin exBaseData.N) :
    exBaseData.subinterval j = Icc ((j.1 : ℝ) / 6) (((j.1 : ℝ) + 1) / 6) := by
  rw [RFIFData.subinterval_def]
  change Icc (exX ⟨j.1, _⟩) (exX ⟨j.1 + 1, _⟩) = _
  simp [exX]

private lemma exBaseData_domainInterval (i : Fin exBaseData.N) :
    exBaseData.domainInterval i =
      Icc (((exL ⟨i.1, exBaseData_N ▸ i.isLt⟩).1 : ℝ) / 6)
          (((exR ⟨i.1, exBaseData_N ▸ i.isLt⟩).1 : ℝ) / 6) := by
  rw [RFIFData.domainInterval_def]
  change Icc (exX (exL ⟨i.1, _⟩)) (exX (exR ⟨i.1, _⟩)) = _
  simp [exX]

private lemma exBaseData_adj_iff (j i : Fin exBaseData.N) :
    (rfifDigraph exBaseData).Adj j i ↔
      ((i.1 = 0 ∨ i.1 = 3) ∧ (j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4)) ∨
      ((i.1 = 1 ∨ i.1 = 2) ∧ (j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3)) ∨
      ((i.1 = 4 ∨ i.1 = 5) ∧ (j.1 = 4 ∨ j.1 = 5)) := by
  rw [rfifDigraph_adj, exBaseData_subinterval, exBaseData_domainInterval]
  have hi6 : i.1 < 6 := exBaseData_N ▸ i.isLt
  have hj6 : j.1 < 6 := exBaseData_N ▸ j.isLt
  have hi_cases : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 := by omega
  have hj_cases : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 ∨ j.1 = 5 := by omega
  rcases hi_cases with hi | hi | hi | hi | hi | hi <;>
    [have hfi : (⟨i.1, exBaseData_N ▸ i.isLt⟩ : Fin 6) = 0 := Fin.ext hi;
     have hfi : (⟨i.1, exBaseData_N ▸ i.isLt⟩ : Fin 6) = 1 := Fin.ext hi;
     have hfi : (⟨i.1, exBaseData_N ▸ i.isLt⟩ : Fin 6) = 2 := Fin.ext hi;
     have hfi : (⟨i.1, exBaseData_N ▸ i.isLt⟩ : Fin 6) = 3 := Fin.ext hi;
     have hfi : (⟨i.1, exBaseData_N ▸ i.isLt⟩ : Fin 6) = 4 := Fin.ext hi;
     have hfi : (⟨i.1, exBaseData_N ▸ i.isLt⟩ : Fin 6) = 5 := Fin.ext hi] <;>
    rcases hj_cases with hj | hj | hj | hj | hj | hj <;>
    (rw [hfi, hi, hj]; simp [exL, exR]; norm_num [Icc_subset_Icc_iff])

private lemma exBaseData_zero_no_out (k : Fin exBaseData.N) :
    ¬ (rfifDigraph exBaseData).Adj (⟨0, by rw [exBaseData_N]; omega⟩) k := by
  rw [exBaseData_adj_iff]; dsimp; omega

private lemma exBaseData_no_path_to_zero {u v : Fin exBaseData.N}
    (hp : HasPathIn exBaseData Set.univ u v) : u.1 ≠ 0 := by
  rw [hasPathIn_def] at hp
  induction hp with
  | @single y hy =>
    intro hu0
    have heq : u = ⟨0, by rw [exBaseData_N]; omega⟩ := Fin.ext hu0
    rw [heq] at hy
    exact exBaseData_zero_no_out y hy.2.2
  | @tail _ _ _ _ ih => exact ih

private lemma exBaseData_reach_four_five {u v : Fin exBaseData.N}
    (hp : HasPathIn exBaseData Set.univ u v) (hv : v.1 = 4 ∨ v.1 = 5) :
    u.1 = 4 ∨ u.1 = 5 := by
  rw [hasPathIn_def] at hp
  induction hp with
  | @single y hy =>
    rw [exBaseData_adj_iff] at hy
    rcases hv with h4 | h5 <;> rcases hy.2.2 with h | h | h <;> omega
  | @tail _ _ _ hxy ih =>
    apply ih
    rw [exBaseData_adj_iff] at hxy
    rcases hv with h4 | h5 <;> rcases hxy.2.2 with h | h | h <;> omega

private lemma exBaseData_no_path_from_oneTwoThree_to_fourFive {u v : Fin exBaseData.N}
    (hp : HasPathIn exBaseData Set.univ u v) (hu : u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3) :
    ¬ (v.1 = 4 ∨ v.1 = 5) := fun hv ↦ by
  have := exBaseData_reach_four_five hp hv
  omega

private lemma exBaseData_isSCC_oneTwoThree :
    IsSCC exBaseData ({u : Fin exBaseData.N | u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3}) := by
  let V : Set (Fin exBaseData.N) := {u | u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3}
  let v1 : Fin exBaseData.N := ⟨1, by rw [exBaseData_N]; omega⟩
  let v2 : Fin exBaseData.N := ⟨2, by rw [exBaseData_N]; omega⟩
  let v3 : Fin exBaseData.N := ⟨3, by rw [exBaseData_N]; omega⟩
  have h1V : v1 ∈ V := Or.inl rfl
  have h2V : v2 ∈ V := Or.inr (Or.inl rfl)
  have h3V : v3 ∈ V := Or.inr (Or.inr rfl)
  have he : ∀ a ∈ V, ∀ b ∈ V, HasPathIn exBaseData V b a := by
    intro a ha b hb
    have h21 : HasPathIn exBaseData V v2 v1 :=
      HasPathIn.single h2V h1V ((exBaseData_adj_iff v2 v1).mpr (by dsimp [v1, v2]; omega))
    have h12 : HasPathIn exBaseData V v1 v2 :=
      HasPathIn.single h1V h2V ((exBaseData_adj_iff v1 v2).mpr (by dsimp [v1, v2]; omega))
    have h32 : HasPathIn exBaseData V v3 v2 :=
      HasPathIn.single h3V h2V ((exBaseData_adj_iff v3 v2).mpr (by dsimp [v2, v3]; omega))
    have h23 : HasPathIn exBaseData V v2 v3 :=
      HasPathIn.single h2V h3V ((exBaseData_adj_iff v2 v3).mpr (by dsimp [v2, v3]; omega))
    have ha' : a = v1 ∨ a = v2 ∨ a = v3 := by
      rcases ha with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    have hb' : b = v1 ∨ b = v2 ∨ b = v3 := by
      rcases hb with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
    · exact h12.trans h21
    · exact h21
    · exact h32.trans h21
    · exact h12
    · exact h21.trans h12
    · exact h32
    · exact h12.trans h23
    · exact h23
    · exact h32.trans h23
  rw [isSCC_def, isStronglyConnectedSet_def]
  refine ⟨⟨⟨v1, h1V⟩, he⟩, fun U hU hVU ↦ Subset.antisymm (fun u hu ↦ ?_) hVU⟩
  rw [isStronglyConnectedSet_def] at hU
  have h1U : v1 ∈ U := hVU h1V
  have hpu1 : HasPathIn exBaseData Set.univ u v1 := (hU.2 v1 h1U u hu).mono (subset_univ U)
  have hp1u : HasPathIn exBaseData Set.univ v1 u := (hU.2 u hu v1 h1U).mono (subset_univ U)
  have hu0 : u.1 ≠ 0 := exBaseData_no_path_to_zero hpu1
  have hu45 : ¬ (u.1 = 4 ∨ u.1 = 5) :=
    exBaseData_no_path_from_oneTwoThree_to_fourFive hp1u (Or.inl rfl)
  have hu6 : u.1 < 6 := exBaseData_N ▸ u.isLt
  change u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3; omega

private lemma exBaseData_isSCC_fourFive :
    IsSCC exBaseData ({u : Fin exBaseData.N | u.1 = 4 ∨ u.1 = 5}) := by
  let V : Set (Fin exBaseData.N) := {u | u.1 = 4 ∨ u.1 = 5}
  let v4 : Fin exBaseData.N := ⟨4, by rw [exBaseData_N]; omega⟩
  have h4V : v4 ∈ V := Or.inl rfl
  have he : ∀ a ∈ V, ∀ b ∈ V, HasPathIn exBaseData V b a := by
    intro a ha b hb
    refine HasPathIn.single hb ha ((exBaseData_adj_iff b a).mpr ?_)
    rcases ha with ha4 | ha5 <;> rcases hb with hb4 | hb5 <;> omega
  rw [isSCC_def, isStronglyConnectedSet_def]
  refine ⟨⟨⟨v4, h4V⟩, he⟩, fun U hU hVU ↦ Subset.antisymm (fun u hu ↦ ?_) hVU⟩
  rw [isStronglyConnectedSet_def] at hU
  have h4U : v4 ∈ U := hVU h4V
  have hpu4 : HasPathIn exBaseData Set.univ u v4 := (hU.2 v4 h4U u hu).mono (subset_univ U)
  exact exBaseData_reach_four_five hpu4 (Or.inl rfl)

private lemma exBaseData_scc_cases (r : Fin exBaseData.sccCount) :
    (exBaseData.scc r : Finset (Fin exBaseData.N)) =
        {⟨1, by rw [exBaseData_N]; omega⟩,
         ⟨2, by rw [exBaseData_N]; omega⟩,
         ⟨3, by rw [exBaseData_N]; omega⟩} ∨
      (exBaseData.scc r : Finset (Fin exBaseData.N)) =
        {⟨4, by rw [exBaseData_N]; omega⟩,
         ⟨5, by rw [exBaseData_N]; omega⟩} := by
  have hscc := exBaseData.isSCC_scc r
  have hscc' := hscc
  rw [isSCC_def, isStronglyConnectedSet_def] at hscc'
  obtain ⟨v, hv⟩ := hscc'.1.1
  have hvv : HasPathIn exBaseData Set.univ v v := (hscc'.1.2 v hv v hv).mono (subset_univ _)
  have hv0 : v.1 ≠ 0 := exBaseData_no_path_to_zero hvv
  have hv6 : v.1 < 6 := exBaseData_N ▸ v.isLt
  have hcases : v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 ∨ v.1 = 4 ∨ v.1 = 5 := by omega
  rcases hcases with h | h | h | h | h
  · left; ext u; have heq := hscc.eq_of_mem exBaseData_isSCC_oneTwoThree hv (Or.inl h)
    have hmem : u ∈ (exBaseData.scc r : Set (Fin exBaseData.N)) ↔
        u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3 := by rw [heq]; rfl
    simpa [Fin.ext_iff] using hmem
  · left; ext u; have heq := hscc.eq_of_mem exBaseData_isSCC_oneTwoThree hv (Or.inr (Or.inl h))
    have hmem : u ∈ (exBaseData.scc r : Set (Fin exBaseData.N)) ↔
        u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3 := by rw [heq]; rfl
    simpa [Fin.ext_iff] using hmem
  · left; ext u; have heq := hscc.eq_of_mem exBaseData_isSCC_oneTwoThree hv (Or.inr (Or.inr h))
    have hmem : u ∈ (exBaseData.scc r : Set (Fin exBaseData.N)) ↔
        u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3 := by rw [heq]; rfl
    simpa [Fin.ext_iff] using hmem
  · right; ext u; have heq := hscc.eq_of_mem exBaseData_isSCC_fourFive hv (Or.inl h)
    have hmem : u ∈ (exBaseData.scc r : Set (Fin exBaseData.N)) ↔
        u.1 = 4 ∨ u.1 = 5 := by rw [heq]; rfl
    simpa [Fin.ext_iff] using hmem
  · right; ext u; have heq := hscc.eq_of_mem exBaseData_isSCC_fourFive hv (Or.inr h)
    have hmem : u ∈ (exBaseData.scc r : Set (Fin exBaseData.N)) ↔
        u.1 = 4 ∨ u.1 = 5 := by rw [heq]; rfl
    simpa [Fin.ext_iff] using hmem

/-- The concrete 6-subinterval generalized affine RFIF from Section 6 (`L1809-L1827`). -/
noncomputable def exampleRFIF : GenAffineRFIF where
  toRFIFData := exBaseData
  a := exA
  b := exB
  S := exS
  q := exQ
  hL_eq := fun _ _ ↦ rfl
  hF_eq := fun _ _ _ ↦ rfl
  hA1 := fun n ↦ by
    change exX ⟨n.1 + 1, _⟩ - exX ⟨n.1, _⟩ = (exX ⟨6, _⟩ - exX ⟨0, _⟩) / 6
    simp [exX]; ring
  hA2 := ex_hA2
  hA3 := ex_hA3
  hA4 := fun r₀ ↦ by
    rcases exBaseData_scc_cases r₀ with h | h
    · refine ⟨3, by norm_num, fun n hn ↦ ?_⟩
      rw [h] at hn
      have hn123 : n.1 = 1 ∨ n.1 = 2 ∨ n.1 = 3 := by
        simpa [Fin.ext_iff] using hn
      change (exX (exR ⟨n.1, _⟩) - exX (exL ⟨n.1, _⟩)) /
          (exX ⟨n.1 + 1, _⟩ - exX ⟨n.1, _⟩) = 3
      rcases hn123 with h1 | h2 | h3
      · have hfin : (⟨n.1, exBaseData_N ▸ n.isLt⟩ : Fin 6) = 1 := Fin.ext h1
        rw [hfin]; simp [exX, exL, exR]; ring
      · have hfin : (⟨n.1, exBaseData_N ▸ n.isLt⟩ : Fin 6) = 2 := Fin.ext h2
        rw [hfin]; simp [exX, exL, exR]; ring
      · have hfin : (⟨n.1, exBaseData_N ▸ n.isLt⟩ : Fin 6) = 3 := Fin.ext h3
        rw [hfin]; simp [exX, exL, exR]; ring
    · refine ⟨2, by norm_num, fun n hn ↦ ?_⟩
      rw [h] at hn
      have hn45 : n.1 = 4 ∨ n.1 = 5 := by
        simpa [Fin.ext_iff] using hn
      change (exX (exR ⟨n.1, _⟩) - exX (exL ⟨n.1, _⟩)) /
          (exX ⟨n.1 + 1, _⟩ - exX ⟨n.1, _⟩) = 2
      rcases hn45 with h4 | h5
      · have hfin : (⟨n.1, exBaseData_N ▸ n.isLt⟩ : Fin 6) = 4 := Fin.ext h4
        rw [hfin]; simp [exX, exL, exR]; ring
      · have hfin : (⟨n.1, exBaseData_N ▸ n.isLt⟩ : Fin 6) = 5 := Fin.ext h5
        rw [hfin]; simp [exX, exL, exR]; ring

/-- Number of subintervals `exampleRFIF.N = 6`. -/
@[simp]
theorem exampleRFIF_N : exampleRFIF.N = 6 := by rfl

/-- Node values `exampleRFIF.x k = k.1 / 6`. -/
@[simp]
theorem exampleRFIF_x_eq (k : Fin (exampleRFIF.N + 1)) :
    exampleRFIF.x k = (k.1 : ℝ) / 6 := by rfl

/-- Interpolation ordinates `exampleRFIF.y k = if k.1 = 5 then 0 else 1`. -/
@[simp]
theorem exampleRFIF_y_eq (k : Fin (exampleRFIF.N + 1)) :
    exampleRFIF.y k = if k.1 = 5 then 0 else 1 := by rfl

/-- Domain left endpoint index formula on `exampleRFIF`. -/
theorem exampleRFIF_l_eq (n : Fin exampleRFIF.N) :
    (exampleRFIF.l n).1 = (exL ⟨n.1, exampleRFIF_N ▸ n.isLt⟩).1 := by rfl

/-- Domain right endpoint index formula on `exampleRFIF`. -/
theorem exampleRFIF_r_eq (n : Fin exampleRFIF.N) :
    (exampleRFIF.r n).1 = (exR ⟨n.1, exampleRFIF_N ▸ n.isLt⟩).1 := by rfl

/-- Horizontal slope formula on `exampleRFIF`. -/
@[simp]
theorem exampleRFIF_a_eq (n : Fin exampleRFIF.N) :
    exampleRFIF.a n = exA ⟨n.1, exampleRFIF_N ▸ n.isLt⟩ := by rfl

/-- Horizontal shift formula on `exampleRFIF`. -/
@[simp]
theorem exampleRFIF_b_eq (n : Fin exampleRFIF.N) :
    exampleRFIF.b n = exB ⟨n.1, exampleRFIF_N ▸ n.isLt⟩ := by rfl

/-- Vertical scaling formula on `exampleRFIF`. -/
@[simp]
theorem exampleRFIF_S_eq (n : Fin exampleRFIF.N) (u : ℝ) :
    exampleRFIF.S n u = exS ⟨n.1, exampleRFIF_N ▸ n.isLt⟩ u := by rfl

/-- Vertical offset formula on `exampleRFIF`. -/
@[simp]
theorem exampleRFIF_q_eq (n : Fin exampleRFIF.N) (u : ℝ) :
    exampleRFIF.q n u = exQ ⟨n.1, exampleRFIF_N ▸ n.isLt⟩ u := by rfl

/-- Contraction map formula on `exampleRFIF`. -/
@[simp]
theorem exampleRFIF_L_eq (n : Fin exampleRFIF.N) (u : ℝ) :
    exampleRFIF.L n u = exA ⟨n.1, exampleRFIF_N ▸ n.isLt⟩ * u +
      exB ⟨n.1, exampleRFIF_N ▸ n.isLt⟩ := by rfl

/-- Subinterval formula on `exampleRFIF`. -/
@[simp]
theorem exampleRFIF_subinterval_eq (n : Fin exampleRFIF.N) :
    exampleRFIF.subinterval n = Icc ((n.1 : ℝ) / 6) (((n.1 : ℝ) + 1) / 6) := by
  rw [RFIFData.subinterval_def, exampleRFIF_x_eq, exampleRFIF_x_eq, Fin.val_castSucc, Fin.val_succ,
    Nat.cast_add, Nat.cast_one]

/-- Domain interval formula on `exampleRFIF`. -/
@[simp]
theorem exampleRFIF_domainInterval_eq (n : Fin exampleRFIF.N) :
    exampleRFIF.domainInterval n =
      Icc (((exL ⟨n.1, exampleRFIF_N ▸ n.isLt⟩).1 : ℝ) / 6)
          (((exR ⟨n.1, exampleRFIF_N ▸ n.isLt⟩).1 : ℝ) / 6) := by
  rw [RFIFData.domainInterval_def, exampleRFIF_x_eq, exampleRFIF_x_eq,
    exampleRFIF_l_eq, exampleRFIF_r_eq]

/-- Total interval formula `exampleRFIF.totalInterval = Icc 0 1`. -/
@[simp]
theorem exampleRFIF_totalInterval_eq : exampleRFIF.totalInterval = Icc 0 1 := by
  rw [RFIFData.totalInterval_def, exampleRFIF_x_eq, exampleRFIF_x_eq, Fin.val_zero, Fin.val_last,
    exampleRFIF_N]
  norm_num

/-- Uniform step length `exampleRFIF.stepLen = 1 / 6`. -/
@[simp]
theorem exampleRFIF_stepLen_eq : exampleRFIF.stepLen = 1 / 6 := by
  rw [GenAffineRFIF.stepLen_eq, exampleRFIF_x_eq, exampleRFIF_x_eq, Fin.val_zero, Fin.val_last,
    exampleRFIF_N]
  norm_num

/-- `Fin.val` value of `0 : Fin exampleRFIF.N`. -/
theorem exampleRFIF_fin0 : (0 : Fin exampleRFIF.N).1 = 0 :=
  fin_val_ofNat_lt 0 (by rw [exampleRFIF_N]; omega)

/-- `Fin.val` value of `1 : Fin exampleRFIF.N`. -/
theorem exampleRFIF_fin1 : (1 : Fin exampleRFIF.N).1 = 1 :=
  fin_val_ofNat_lt 1 (by rw [exampleRFIF_N]; omega)

/-- `Fin.val` value of `2 : Fin exampleRFIF.N`. -/
theorem exampleRFIF_fin2 : (2 : Fin exampleRFIF.N).1 = 2 :=
  fin_val_ofNat_lt 2 (by rw [exampleRFIF_N]; omega)

/-- `Fin.val` value of `3 : Fin exampleRFIF.N`. -/
theorem exampleRFIF_fin3 : (3 : Fin exampleRFIF.N).1 = 3 :=
  fin_val_ofNat_lt 3 (by rw [exampleRFIF_N]; omega)

/-- `Fin.val` value of `4 : Fin exampleRFIF.N`. -/
theorem exampleRFIF_fin4 : (4 : Fin exampleRFIF.N).1 = 4 :=
  fin_val_ofNat_lt 4 (by rw [exampleRFIF_N]; omega)

/-- `Fin.val` value of `5 : Fin exampleRFIF.N`. -/
theorem exampleRFIF_fin5 : (5 : Fin exampleRFIF.N).1 = 5 :=
  fin_val_ofNat_lt 5 (by rw [exampleRFIF_N]; omega)

/-- `Fin.val` value of `4 : Fin (exampleRFIF.N + 1)`. -/
theorem exampleRFIF_fin6_4 : (4 : Fin (exampleRFIF.N + 1)).1 = 4 :=
  fin_val_ofNat_lt 4 (by rw [exampleRFIF_N]; omega)

/-- `Fin.val` value of `5 : Fin (exampleRFIF.N + 1)`. -/
theorem exampleRFIF_fin6_5 : (5 : Fin (exampleRFIF.N + 1)).1 = 5 :=
  fin_val_ofNat_lt 5 (by rw [exampleRFIF_N]; omega)

/-- `Fin.val` value of `6 : Fin (exampleRFIF.N + 1)`. -/
theorem exampleRFIF_fin6_6 : (6 : Fin (exampleRFIF.N + 1)).1 = 6 :=
  fin_val_ofNat_lt 6 (by rw [exampleRFIF_N]; omega)

private lemma exFin_eq_of_val {n : Fin exampleRFIF.N} {k : Fin 6} (hk : n.1 = k.1) :
    (⟨n.1, exampleRFIF_N ▸ n.isLt⟩ : Fin 6) = k := Fin.ext hk

/-- Explicit evaluation of `exampleRFIF.domainInterval` by subinterval index. -/
theorem exampleRFIF_domainInterval_of_val (n : Fin exampleRFIF.N) :
    (n.1 = 0 → exampleRFIF.domainInterval n = Icc (1 / 3) (5 / 6)) ∧
    (n.1 = 1 → exampleRFIF.domainInterval n = Icc (1 / 6) (2 / 3)) ∧
    (n.1 = 2 → exampleRFIF.domainInterval n = Icc (1 / 6) (2 / 3)) ∧
    (n.1 = 3 → exampleRFIF.domainInterval n = Icc (1 / 3) (5 / 6)) ∧
    (n.1 = 4 → exampleRFIF.domainInterval n = Icc (2 / 3) 1) ∧
    (n.1 = 5 → exampleRFIF.domainInterval n = Icc (2 / 3) 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hn <;>
    rw [exampleRFIF_domainInterval_eq] <;>
    [rw [exFin_eq_of_val (k := 0) hn]; rw [exFin_eq_of_val (k := 1) hn];
     rw [exFin_eq_of_val (k := 2) hn]; rw [exFin_eq_of_val (k := 3) hn];
     rw [exFin_eq_of_val (k := 4) hn]; rw [exFin_eq_of_val (k := 5) hn]] <;>
    simp [exL, exR] <;> norm_num

/-- Explicit evaluation of `exampleRFIF.a` by subinterval index. -/
theorem exampleRFIF_a_of_val (n : Fin exampleRFIF.N) :
    (n.1 = 0 → exampleRFIF.a n = 1 / 3) ∧
    (n.1 = 1 → exampleRFIF.a n = 1 / 3) ∧
    (n.1 = 2 → exampleRFIF.a n = 1 / 3) ∧
    (n.1 = 3 → exampleRFIF.a n = 1 / 3) ∧
    (n.1 = 4 → exampleRFIF.a n = 1 / 2) ∧
    (n.1 = 5 → exampleRFIF.a n = -1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hn <;>
    rw [exampleRFIF_a_eq] <;>
    [rw [exFin_eq_of_val (k := 0) hn]; rw [exFin_eq_of_val (k := 1) hn];
     rw [exFin_eq_of_val (k := 2) hn]; rw [exFin_eq_of_val (k := 3) hn];
     rw [exFin_eq_of_val (k := 4) hn]; rw [exFin_eq_of_val (k := 5) hn]] <;>
    simp [exA]

/-- Explicit evaluation of `exampleRFIF.b` by subinterval index. -/
theorem exampleRFIF_b_of_val (n : Fin exampleRFIF.N) :
    (n.1 = 0 → exampleRFIF.b n = -1 / 9) ∧
    (n.1 = 1 → exampleRFIF.b n = 1 / 9) ∧
    (n.1 = 2 → exampleRFIF.b n = 5 / 18) ∧
    (n.1 = 3 → exampleRFIF.b n = 7 / 18) ∧
    (n.1 = 4 → exampleRFIF.b n = 1 / 3) ∧
    (n.1 = 5 → exampleRFIF.b n = 4 / 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hn <;>
    rw [exampleRFIF_b_eq] <;>
    [rw [exFin_eq_of_val (k := 0) hn]; rw [exFin_eq_of_val (k := 1) hn];
     rw [exFin_eq_of_val (k := 2) hn]; rw [exFin_eq_of_val (k := 3) hn];
     rw [exFin_eq_of_val (k := 4) hn]; rw [exFin_eq_of_val (k := 5) hn]] <;>
    simp [exB]

/-- Explicit evaluation of `exampleRFIF.S` by subinterval index. -/
theorem exampleRFIF_S_of_val (n : Fin exampleRFIF.N) (u : ℝ) :
    (n.1 = 0 → exampleRFIF.S n u = 1 / 2) ∧
    (n.1 = 1 → exampleRFIF.S n u = (-2 / 5) * u + 49 / 60) ∧
    (n.1 = 2 → exampleRFIF.S n u = (-1 / 5) * u + 47 / 60) ∧
    (n.1 = 3 → exampleRFIF.S n u = (3 / 5) * u + 2 / 5) ∧
    (n.1 = 4 → exampleRFIF.S n u = (2 / 5) * u + 13 / 30) ∧
    (n.1 = 5 → exampleRFIF.S n u = -1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hn <;>
    rw [exampleRFIF_S_eq] <;>
    [rw [exFin_eq_of_val (k := 0) hn]; rw [exFin_eq_of_val (k := 1) hn];
     rw [exFin_eq_of_val (k := 2) hn]; rw [exFin_eq_of_val (k := 3) hn];
     rw [exFin_eq_of_val (k := 4) hn]; rw [exFin_eq_of_val (k := 5) hn]] <;>
    simp [exS, exSSlope, exSConst]

/-- Explicit evaluation of `exampleRFIF.q` by subinterval index. -/
theorem exampleRFIF_q_of_val (n : Fin exampleRFIF.N) (u : ℝ) :
    (n.1 = 0 → exampleRFIF.q n u = u + 1 / 6) ∧
    (n.1 = 1 → exampleRFIF.q n u = (2 / 5) * u + 11 / 60) ∧
    (n.1 = 2 → exampleRFIF.q n u = (1 / 5) * u + 13 / 60) ∧
    (n.1 = 3 → exampleRFIF.q n u = (6 / 5) * u) ∧
    (n.1 = 4 → exampleRFIF.q n u = (-17 / 5) * u + 77 / 30) ∧
    (n.1 = 5 → exampleRFIF.q n u = (-3) * u + 7 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hn <;>
    rw [exampleRFIF_q_eq] <;>
    [rw [exFin_eq_of_val (k := 0) hn]; rw [exFin_eq_of_val (k := 1) hn];
     rw [exFin_eq_of_val (k := 2) hn]; rw [exFin_eq_of_val (k := 3) hn];
     rw [exFin_eq_of_val (k := 4) hn]; rw [exFin_eq_of_val (k := 5) hn]] <;>
    simp [exQ, exQSlope, exQConst]

/-- Explicit evaluation of `exampleRFIF.L` by subinterval index. -/
theorem exampleRFIF_L_of_val (n : Fin exampleRFIF.N) (u : ℝ) :
    (n.1 = 0 → exampleRFIF.L n u = (1 / 3) * u - 1 / 9) ∧
    (n.1 = 1 → exampleRFIF.L n u = (1 / 3) * u + 1 / 9) ∧
    (n.1 = 2 → exampleRFIF.L n u = (1 / 3) * u + 5 / 18) ∧
    (n.1 = 3 → exampleRFIF.L n u = (1 / 3) * u + 7 / 18) ∧
    (n.1 = 4 → exampleRFIF.L n u = (1 / 2) * u + 1 / 3) ∧
    (n.1 = 5 → exampleRFIF.L n u = (-1 / 2) * u + 4 / 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hn <;>
    rw [exampleRFIF_L_eq] <;>
    [rw [exFin_eq_of_val (k := 0) hn]; rw [exFin_eq_of_val (k := 1) hn];
     rw [exFin_eq_of_val (k := 2) hn]; rw [exFin_eq_of_val (k := 3) hn];
     rw [exFin_eq_of_val (k := 4) hn]; rw [exFin_eq_of_val (k := 5) hn]] <;>
    simp [exA, exB]; ring

/-- Exact SCC decomposition for `exampleRFIF`: there exist `r₁, r₂` with
`scc r₁ = {1, 2, 3}` ($T_1 = 3$) and `scc r₂ = {4, 5}` ($T_2 = 2$), covering all SCCs. -/
theorem exampleRFIF_scc_decomposition :
    ∃ r₁ r₂ : Fin exampleRFIF.sccCount,
      r₁ ≠ r₂ ∧
      exampleRFIF.toRFIFData.scc r₁ = {1, 2, 3} ∧
      exampleRFIF.toRFIFData.scc r₂ = {4, 5} ∧
      exampleRFIF.period r₁ = 3 ∧
      exampleRFIF.period r₂ = 2 ∧
      ∀ r : Fin exampleRFIF.sccCount, r = r₁ ∨ r = r₂ := by
  obtain ⟨r₁, hr₁⟩ := exBaseData.exists_scc_eq_of_isSCC exBaseData_isSCC_oneTwoThree
  obtain ⟨r₂, hr₂⟩ := exBaseData.exists_scc_eq_of_isSCC exBaseData_isSCC_fourFive
  have hr₁' : exampleRFIF.toRFIFData.scc r₁ = {1, 2, 3} := by
    ext u
    let u' : Fin exBaseData.N := ⟨u.1, u.isLt⟩
    have hu' : u' ∈ (exBaseData.scc r₁ : Set (Fin exBaseData.N)) ↔
        u'.1 = 1 ∨ u'.1 = 2 ∨ u'.1 = 3 := by rw [hr₁]; rfl
    have hmem : u ∈ exampleRFIF.toRFIFData.scc r₁ ↔ u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3 := hu'
    rw [hmem]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      exampleRFIF_fin1, exampleRFIF_fin2, exampleRFIF_fin3]
  have hr₂' : exampleRFIF.toRFIFData.scc r₂ = {4, 5} := by
    ext u
    let u' : Fin exBaseData.N := ⟨u.1, u.isLt⟩
    have hu' : u' ∈ (exBaseData.scc r₂ : Set (Fin exBaseData.N)) ↔
        u'.1 = 4 ∨ u'.1 = 5 := by rw [hr₂]; rfl
    have hmem : u ∈ exampleRFIF.toRFIFData.scc r₂ ↔ u.1 = 4 ∨ u.1 = 5 := hu'
    rw [hmem]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      exampleRFIF_fin4, exampleRFIF_fin5]
  have hne : r₁ ≠ r₂ := fun h ↦ by
    have heq : exampleRFIF.toRFIFData.scc r₁ = exampleRFIF.toRFIFData.scc r₂ :=
      congrArg exampleRFIF.toRFIFData.scc h
    rw [hr₁', hr₂'] at heq
    have h1 : (1 : Fin exampleRFIF.N) ∈ ({4, 5} : Finset (Fin exampleRFIF.N)) :=
      heq ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      exampleRFIF_fin1, exampleRFIF_fin4, exampleRFIF_fin5] at h1
    omega
  have hT₁ : exampleRFIF.period r₁ = 3 := by
    have hr_sub := exampleRFIF.r_sub_l_eq_period r₁ (n := 1) (by rw [hr₁']; simp)
    rw [exampleRFIF_r_eq, exampleRFIF_l_eq] at hr_sub
    have hfin1 : (⟨(1 : Fin exampleRFIF.N).1, exampleRFIF_N ▸ (1 : Fin exampleRFIF.N).isLt⟩ :
        Fin 6) = 1 := Fin.ext exampleRFIF_fin1
    rw [hfin1] at hr_sub
    have hval : (exR 1).1 - (exL 1).1 = 3 := by decide
    linarith
  have hT₂ : exampleRFIF.period r₂ = 2 := by
    have hr_sub := exampleRFIF.r_sub_l_eq_period r₂ (n := 4) (by rw [hr₂']; simp)
    rw [exampleRFIF_r_eq, exampleRFIF_l_eq] at hr_sub
    have hfin4 : (⟨(4 : Fin exampleRFIF.N).1, exampleRFIF_N ▸ (4 : Fin exampleRFIF.N).isLt⟩ :
        Fin 6) = 4 := Fin.ext exampleRFIF_fin4
    rw [hfin4] at hr_sub
    have hval : (exR 4).1 - (exL 4).1 = 2 := by decide
    linarith
  refine ⟨r₁, r₂, hne, hr₁', hr₂', hT₁, hT₂, fun r ↦ ?_⟩
  rcases exBaseData_scc_cases r with h | h
  · left
    apply exampleRFIF.toRFIFData.scc_injective
    rw [hr₁']
    ext u
    let u' : Fin exBaseData.N := ⟨u.1, u.isLt⟩
    have hu' : u' ∈ exBaseData.scc r ↔ u'.1 = 1 ∨ u'.1 = 2 ∨ u'.1 = 3 := by
      rw [h]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    have hu : u ∈ exampleRFIF.toRFIFData.scc r ↔ u.1 = 1 ∨ u.1 = 2 ∨ u.1 = 3 := hu'
    rw [hu]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      exampleRFIF_fin1, exampleRFIF_fin2, exampleRFIF_fin3]
  · right
    apply exampleRFIF.toRFIFData.scc_injective
    rw [hr₂']
    ext u
    let u' : Fin exBaseData.N := ⟨u.1, u.isLt⟩
    have hu' : u' ∈ exBaseData.scc r ↔ u'.1 = 4 ∨ u'.1 = 5 := by
      rw [h]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    have hu : u ∈ exampleRFIF.toRFIFData.scc r ↔ u.1 = 4 ∨ u.1 = 5 := hu'
    rw [hu]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      exampleRFIF_fin4, exampleRFIF_fin5]

/-- First SCC index `rOne` corresponding to $\Lambda_1 = \{1, 2, 3\}$ (`0`-indexed). -/
noncomputable def rOne : Fin exampleRFIF.sccCount := exampleRFIF_scc_decomposition.choose

/-- Second SCC index `rTwo` corresponding to $\Lambda_2 = \{4, 5\}$ (`0`-indexed). -/
noncomputable def rTwo : Fin exampleRFIF.sccCount :=
  exampleRFIF_scc_decomposition.choose_spec.choose

/-- Distinctness `rOne ≠ rTwo`. -/
theorem rOne_ne_rTwo : rOne ≠ rTwo := exampleRFIF_scc_decomposition.choose_spec.choose_spec.1

/-- Membership set `scc rOne = {1, 2, 3}`. -/
theorem scc_rOne : exampleRFIF.toRFIFData.scc rOne = {1, 2, 3} :=
  exampleRFIF_scc_decomposition.choose_spec.choose_spec.2.1

/-- Membership set `scc rTwo = {4, 5}`. -/
theorem scc_rTwo : exampleRFIF.toRFIFData.scc rTwo = {4, 5} :=
  exampleRFIF_scc_decomposition.choose_spec.choose_spec.2.2.1

/-- Contraction ratio `period rOne = 3`. -/
theorem period_rOne : exampleRFIF.period rOne = 3 :=
  exampleRFIF_scc_decomposition.choose_spec.choose_spec.2.2.2.1

/-- Contraction ratio `period rTwo = 2`. -/
theorem period_rTwo : exampleRFIF.period rTwo = 2 :=
  exampleRFIF_scc_decomposition.choose_spec.choose_spec.2.2.2.2.1

/-- Exhaustive SCC classification `r = rOne ∨ r = rTwo` on `exampleRFIF`. -/
theorem scc_cases (r : Fin exampleRFIF.sccCount) : r = rOne ∨ r = rTwo :=
  exampleRFIF_scc_decomposition.choose_spec.choose_spec.2.2.2.2.2 r

end ExampleConstruction

section ErrataCounterexamples

/-- **Case-1 Erratum Counterexample (`RFIF-JLLR-1002.tex:328`)**:
vertex `0` of `exampleRFIF` has no positive-length self-path and belongs to no SCC. -/
theorem exampleRFIF_no_self_path_zero :
    ¬ HasPathIn exampleRFIF.toRFIFData Set.univ 0 0 ∧
      ∀ r : Fin exampleRFIF.sccCount, (0 : Fin exampleRFIF.N) ∉ exampleRFIF.toRFIFData.scc r := by
  refine ⟨fun hp ↦ exBaseData_no_path_to_zero (hp : HasPathIn exBaseData Set.univ _ _)
    exampleRFIF_fin0, fun r h0 ↦ ?_⟩
  rcases scc_cases r with rfl | rfl
  · rw [scc_rOne] at h0
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      exampleRFIF_fin0, exampleRFIF_fin1, exampleRFIF_fin2, exampleRFIF_fin3] at h0
    omega
  · rw [scc_rTwo] at h0
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      exampleRFIF_fin0, exampleRFIF_fin4, exampleRFIF_fin5] at h0
    omega

private noncomputable def ibX (k : Fin 5) : ℝ := (k.1 : ℝ) / 4
private noncomputable def ibY (_ : Fin 5) : ℝ := 0
private def ibL : Fin 4 → Fin 5 := ![1, 1, 1, 0]
private def ibR : Fin 4 → Fin 5 := ![4, 3, 3, 3]
private noncomputable def ibA : Fin 4 → ℝ := ![1 / 3, 1 / 2, 1 / 2, 1 / 3]
private noncomputable def ibB : Fin 4 → ℝ := ![-1 / 12, 1 / 8, 3 / 8, 3 / 4]
private noncomputable def ibS (_ : Fin 4) (_ : ℝ) : ℝ := 1 / 2
private noncomputable def ibQ (_ : Fin 4) (_ : ℝ) : ℝ := 0

private lemma ibX_strictMono : StrictMono ibX :=
  fun _ _ hab ↦ div_lt_div_of_pos_right (by exact_mod_cast hab) (by norm_num)

private lemma ibL_lt_ibR (n : Fin 4) : ibL n < ibR n := by fin_cases n <;> decide

private lemma ibL_bij (n : Fin 4) :
    BijOn (fun u ↦ ibA n * u + ibB n) (Icc (ibX (ibL n)) (ibX (ibR n)))
      (Icc (ibX n.castSucc) (ibX n.succ)) := by
  fin_cases n <;> refine bijOn_affine_of_endpoints (by norm_num [ibA]) ?_ <;> left <;>
    norm_num [ibA, ibB, ibX, ibL, ibR]

private lemma ibW_interp (n : Fin 4) :
    (fun p : ℝ × ℝ ↦ (ibA n * p.1 + ibB n, ibS n p.1 * p.2 + ibQ n p.1)) ''
      {(ibX (ibL n), ibY (ibL n)), (ibX (ibR n), ibY (ibR n))} =
      {(ibX n.castSucc, ibY n.castSucc), (ibX n.succ, ibY n.succ)} := by
  fin_cases n <;> refine pair_image_eq_of_endpoints ?_ <;> left <;>
    simp only [Prod.mk.injEq, ibA, ibB, ibS, ibQ, ibX, ibY, ibL, ibR] <;> norm_num

private lemma ib_hA2 (n : Fin 4) :
    ContinuousOn (ibS n) (Icc (ibX (ibL n)) (ibX (ibR n))) ∧
      BoundedVariationOn (ibS n) (Icc (ibX (ibL n)) (ibX (ibR n))) ∧
      ∀ u ∈ Icc (ibX (ibL n)) (ibX (ibR n)), |ibS n u| < 1 :=
  ⟨continuousOn_const, boundedVariationOn_const_fn (1 / 2) _, fun _ _ ↦ by norm_num [ibS]⟩

private lemma ib_hA3 (n : Fin 4) :
    ContinuousOn (ibQ n) (Icc (ibX (ibL n)) (ibX (ibR n))) ∧
      BoundedVariationOn (ibQ n) (Icc (ibX (ibL n)) (ibX (ibR n))) :=
  ⟨continuousOn_const, boundedVariationOn_const_fn 0 _⟩

private noncomputable def ibBaseData : RFIFData :=
  GenAffineRFIF.mkRFIFDataOfAffine 4 (by norm_num) ibX ibX_strictMono ibY ibL ibR
    ibL_lt_ibR ibA ibB ibS ibQ ibL_bij (fun n ↦ by fin_cases n <;> norm_num [ibA])
    ibW_interp (fun n ↦ ⟨(ib_hA2 n).1, (ib_hA2 n).2.2⟩) (fun n ↦ (ib_hA3 n).1)

private lemma ibBaseData_N : ibBaseData.N = 4 := by rfl

private lemma ibBaseData_adj_iff (j i : Fin ibBaseData.N) :
    (rfifDigraph ibBaseData).Adj j i ↔
      (i.1 = 0 ∧ (j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3)) ∨
      ((i.1 = 1 ∨ i.1 = 2) ∧ (j.1 = 1 ∨ j.1 = 2)) ∨
      (i.1 = 3 ∧ (j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2)) := by
  rw [rfifDigraph_adj, RFIFData.subinterval_def, RFIFData.domainInterval_def]
  have hsub : Icc (ibBaseData.x j.castSucc) (ibBaseData.x j.succ) =
      Icc ((j.1 : ℝ) / 4) (((j.1 : ℝ) + 1) / 4) := by
    change Icc (ibX ⟨j.1, _⟩) (ibX ⟨j.1 + 1, _⟩) = _; simp [ibX]
  rw [hsub]
  change _ ⊆ Icc (ibX (ibL ⟨i.1, _⟩)) (ibX (ibR ⟨i.1, _⟩)) ↔ _
  have hi4 : i.1 < 4 := ibBaseData_N ▸ i.isLt
  have hj4 : j.1 < 4 := ibBaseData_N ▸ j.isLt
  have hi_cases : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by omega
  have hj_cases : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 := by omega
  rcases hi_cases with hi | hi | hi | hi <;>
    [have hfi : (⟨i.1, ibBaseData_N ▸ i.isLt⟩ : Fin 4) = 0 := Fin.ext hi;
     have hfi : (⟨i.1, ibBaseData_N ▸ i.isLt⟩ : Fin 4) = 1 := Fin.ext hi;
     have hfi : (⟨i.1, ibBaseData_N ▸ i.isLt⟩ : Fin 4) = 2 := Fin.ext hi;
     have hfi : (⟨i.1, ibBaseData_N ▸ i.isLt⟩ : Fin 4) = 3 := Fin.ext hi] <;>
    rcases hj_cases with hj | hj | hj | hj <;>
    (rw [hfi, hi, hj]; simp [ibX, ibL, ibR]; norm_num [Icc_subset_Icc_iff])

private lemma ibBaseData_no_edge_to_one_two {u v : Fin ibBaseData.N}
    (hp : HasPathIn ibBaseData Set.univ u v) (hu : u.1 = 0 ∨ u.1 = 3) :
    ¬ (v.1 = 1 ∨ v.1 = 2) := by
  rw [hasPathIn_def] at hp
  induction hp with
  | @single y hy =>
    rw [ibBaseData_adj_iff] at hy
    rcases hu with h0 | h3 <;> rcases hy.2.2 with h | h | h <;> omega
  | @tail _ _ _ hxy ih =>
    intro hv; apply ih
    rw [ibBaseData_adj_iff] at hxy
    rcases hv with h1 | h2 <;> rcases hxy.2.2 with h' | h' | h' <;> omega

private lemma ibBaseData_isSCC_zeroThree :
    IsSCC ibBaseData ({u : Fin ibBaseData.N | u.1 = 0 ∨ u.1 = 3}) := by
  let V : Set (Fin ibBaseData.N) := {u | u.1 = 0 ∨ u.1 = 3}
  let v0 : Fin ibBaseData.N := ⟨0, by rw [ibBaseData_N]; omega⟩
  let v3 : Fin ibBaseData.N := ⟨3, by rw [ibBaseData_N]; omega⟩
  have h0V : v0 ∈ V := Or.inl rfl
  have h3V : v3 ∈ V := Or.inr rfl
  have h03 : HasPathIn ibBaseData V v0 v3 :=
    HasPathIn.single h0V h3V ((ibBaseData_adj_iff v0 v3).mpr (by dsimp [v0, v3]; omega))
  have h30 : HasPathIn ibBaseData V v3 v0 :=
    HasPathIn.single h3V h0V ((ibBaseData_adj_iff v3 v0).mpr (by dsimp [v0, v3]; omega))
  rw [isSCC_def, isStronglyConnectedSet_def]
  refine ⟨⟨⟨v0, h0V⟩, fun a ha b hb ↦ ?_⟩, fun U hU hVU ↦ Subset.antisymm (fun u hu ↦ ?_) hVU⟩
  · have ha' : a = v0 ∨ a = v3 := by
      rcases ha with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
    have hb' : b = v0 ∨ b = v3 := by
      rcases hb with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact h03.trans h30
    · exact h30
    · exact h03
    · exact h30.trans h03
  · rw [isStronglyConnectedSet_def] at hU
    have h0U : v0 ∈ U := hVU h0V
    have hpu0 : HasPathIn ibBaseData Set.univ u v0 := (hU.2 v0 h0U u hu).mono (subset_univ U)
    have hnot : ¬ (u.1 = 1 ∨ u.1 = 2) := by
      have hp0u : HasPathIn ibBaseData Set.univ v0 u := (hU.2 u hu v0 h0U).mono (subset_univ U)
      exact ibBaseData_no_edge_to_one_two hp0u (Or.inl rfl)
    have hu4 : u.1 < 4 := ibBaseData_N ▸ u.isLt
    change u.1 = 0 ∨ u.1 = 3; omega

private lemma ibBaseData_isSCC_oneTwo :
    IsSCC ibBaseData ({u : Fin ibBaseData.N | u.1 = 1 ∨ u.1 = 2}) := by
  let V : Set (Fin ibBaseData.N) := {u | u.1 = 1 ∨ u.1 = 2}
  let v1 : Fin ibBaseData.N := ⟨1, by rw [ibBaseData_N]; omega⟩
  have h1V : v1 ∈ V := Or.inl rfl
  rw [isSCC_def, isStronglyConnectedSet_def]
  refine ⟨⟨⟨v1, h1V⟩, fun a ha b hb ↦ HasPathIn.single hb ha ((ibBaseData_adj_iff b a).mpr
    (by rcases ha with h1 | h2 <;> rcases hb with h1' | h2' <;> omega))⟩,
    fun U hU hVU ↦ Subset.antisymm (fun u hu ↦ ?_) hVU⟩
  rw [isStronglyConnectedSet_def] at hU
  have h1U : v1 ∈ U := hVU h1V
  have hpu1 : HasPathIn ibBaseData Set.univ u v1 := (hU.2 v1 h1U u hu).mono (subset_univ U)
  have hnot : ¬ (u.1 = 0 ∨ u.1 = 3) := fun hu03 ↦
    ibBaseData_no_edge_to_one_two hpu1 hu03 (Or.inl rfl)
  have hu4 : u.1 < 4 := ibBaseData_N ▸ u.isLt
  change u.1 = 1 ∨ u.1 = 2; omega

private lemma ibBaseData_scc_cases (r : Fin ibBaseData.sccCount) :
    (ibBaseData.scc r : Finset (Fin ibBaseData.N)) =
        {⟨0, by rw [ibBaseData_N]; omega⟩, ⟨3, by rw [ibBaseData_N]; omega⟩} ∨
      (ibBaseData.scc r : Finset (Fin ibBaseData.N)) =
        {⟨1, by rw [ibBaseData_N]; omega⟩, ⟨2, by rw [ibBaseData_N]; omega⟩} := by
  have hscc := ibBaseData.isSCC_scc r
  have hscc' := hscc
  rw [isSCC_def, isStronglyConnectedSet_def] at hscc'
  obtain ⟨v, hv⟩ := hscc'.1.1
  have hv4 : v.1 < 4 := ibBaseData_N ▸ v.isLt
  have hcases : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 := by omega
  rcases hcases with h | h | h | h
  · left; ext u; have heq := hscc.eq_of_mem ibBaseData_isSCC_zeroThree hv (Or.inl h)
    have hmem : u ∈ (ibBaseData.scc r : Set (Fin ibBaseData.N)) ↔
        u.1 = 0 ∨ u.1 = 3 := by rw [heq]; rfl
    change u ∈ ibBaseData.scc r ↔ u.1 = 0 ∨ u.1 = 3 at hmem
    rw [hmem]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  · right; ext u; have heq := hscc.eq_of_mem ibBaseData_isSCC_oneTwo hv (Or.inl h)
    have hmem : u ∈ (ibBaseData.scc r : Set (Fin ibBaseData.N)) ↔
        u.1 = 1 ∨ u.1 = 2 := by rw [heq]; rfl
    change u ∈ ibBaseData.scc r ↔ u.1 = 1 ∨ u.1 = 2 at hmem
    rw [hmem]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  · right; ext u; have heq := hscc.eq_of_mem ibBaseData_isSCC_oneTwo hv (Or.inr h)
    have hmem : u ∈ (ibBaseData.scc r : Set (Fin ibBaseData.N)) ↔
        u.1 = 1 ∨ u.1 = 2 := by rw [heq]; rfl
    change u ∈ ibBaseData.scc r ↔ u.1 = 1 ∨ u.1 = 2 at hmem
    rw [hmem]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  · left; ext u; have heq := hscc.eq_of_mem ibBaseData_isSCC_zeroThree hv (Or.inr h)
    have hmem : u ∈ (ibBaseData.scc r : Set (Fin ibBaseData.N)) ↔
        u.1 = 0 ∨ u.1 = 3 := by rw [heq]; rfl
    change u ∈ ibBaseData.scc r ↔ u.1 = 0 ∨ u.1 = 3 at hmem
    rw [hmem]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]

/-- Explicit generalized affine RFIF witnessing `B_{r, 2} ≠ ⋃₀ ℬ_{r, 2}` at `0`. -/
noncomputable def isolatedBoundaryRFIF : GenAffineRFIF where
  toRFIFData := ibBaseData
  a := ibA
  b := ibB
  S := ibS
  q := ibQ
  hL_eq := fun _ _ ↦ rfl
  hF_eq := fun _ _ _ ↦ rfl
  hA1 := fun n ↦ by
    change ibX ⟨n.1 + 1, _⟩ - ibX ⟨n.1, _⟩ = (ibX ⟨4, _⟩ - ibX ⟨0, _⟩) / 4
    simp [ibX]; ring
  hA2 := ib_hA2
  hA3 := ib_hA3
  hA4 := fun r₀ ↦ by
    rcases ibBaseData_scc_cases r₀ with h | h
    · refine ⟨3, by norm_num, fun n hn ↦ ?_⟩
      rw [h] at hn
      have hn03 : n.1 = 0 ∨ n.1 = 3 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] using hn
      change (ibX (ibR ⟨n.1, _⟩) - ibX (ibL ⟨n.1, _⟩)) /
          (ibX ⟨n.1 + 1, _⟩ - ibX ⟨n.1, _⟩) = 3
      rcases hn03 with h0 | h3
      · have hfin : (⟨n.1, ibBaseData_N ▸ n.isLt⟩ : Fin 4) = 0 := Fin.ext h0
        rw [hfin]; simp [ibX, ibL, ibR]; ring
      · have hfin : (⟨n.1, ibBaseData_N ▸ n.isLt⟩ : Fin 4) = 3 := Fin.ext h3
        rw [hfin]; simp [ibX, ibL, ibR]; ring
    · refine ⟨2, by norm_num, fun n hn ↦ ?_⟩
      rw [h] at hn
      have hn12 : n.1 = 1 ∨ n.1 = 2 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] using hn
      change (ibX (ibR ⟨n.1, _⟩) - ibX (ibL ⟨n.1, _⟩)) /
          (ibX ⟨n.1 + 1, _⟩ - ibX ⟨n.1, _⟩) = 2
      rcases hn12 with h1 | h2
      · have hfin : (⟨n.1, ibBaseData_N ▸ n.isLt⟩ : Fin 4) = 1 := Fin.ext h1
        rw [hfin]; simp [ibX, ibL, ibR]; ring
      · have hfin : (⟨n.1, ibBaseData_N ▸ n.isLt⟩ : Fin 4) = 2 := Fin.ext h2
        rw [hfin]; simp [ibX, ibL, ibR]; ring

/-- **Case-1 Erratum Counterexample (`RFIF-JLLR-1002.tex:349`)**:
for `isolatedBoundaryRFIF`, `0 ∈ B_{r, 2} \ ⋃₀ ℬ_{r, 2}` on the SCC `{0, 3}`. -/
theorem isolatedBoundaryRFIF_point_mem_diff :
    ∃ r : Fin isolatedBoundaryRFIF.sccCount,
      (0 : ℝ) ∈ isolatedBoundaryRFIF.basicSet r 2 \
        ⋃₀ isolatedBoundaryRFIF.basicIntervalSet r 2 := by
  obtain ⟨r, hr⟩ := ibBaseData.exists_scc_eq_of_isSCC ibBaseData_isSCC_zeroThree
  have hN_ib : isolatedBoundaryRFIF.N = 4 := by rfl
  let r' : Fin isolatedBoundaryRFIF.sccCount := r
  have hr' : isolatedBoundaryRFIF.toRFIFData.scc r' =
      {⟨0, by rw [hN_ib]; omega⟩, ⟨3, by rw [hN_ib]; omega⟩} := by
    ext u
    let u' : Fin ibBaseData.N := ⟨u.1, u.isLt⟩
    have hu' : u' ∈ (ibBaseData.scc r : Set (Fin ibBaseData.N)) ↔
        u'.1 = 0 ∨ u'.1 = 3 := by rw [hr]; rfl
    have hmem : u ∈ isolatedBoundaryRFIF.toRFIFData.scc r' ↔ u.1 = 0 ∨ u.1 = 3 := hu'
    rw [hmem]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  refine ⟨r', ?_, ?_⟩
  · rw [show (2 : ℕ) = 1 + 1 from rfl, GenAffineRFIF.basicSet_succ]
    refine mem_iUnion₂.mpr ⟨⟨0, by rw [hN_ib]; omega⟩, by rw [hr']; simp, 1 / 4, ⟨?_, ?_⟩, ?_⟩
    · rw [GenAffineRFIF.basicSet_one]
      refine mem_iUnion₂.mpr ⟨⟨0, by rw [hN_ib]; omega⟩, by rw [hr']; simp, ?_⟩
      rw [RFIFData.mem_subinterval_iff]
      change ibX 0 ≤ 1 / 4 ∧ 1 / 4 ≤ ibX 1
      simp [ibX]
    · rw [RFIFData.mem_domainInterval_iff]
      change ibX (ibL 0) ≤ 1 / 4 ∧ 1 / 4 ≤ ibX (ibR 0)
      simp [ibX, ibL, ibR]; norm_num
    · change ibA 0 * (1 / 4) + ibB 0 = 0
      simp [ibA, ibB]; norm_num
  · simp only [mem_sUnion]
    rintro ⟨E, hE, huE⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, GenAffineRFIF.mem_basicIntervalSet_succ] at hE
    rcases hE with ⟨n, hn, F, hF, hFD, rfl⟩
    rw [GenAffineRFIF.basicIntervalSet_one] at hF
    rcases hF with ⟨m, hm, rfl⟩
    rw [hr'] at hn hm
    obtain ⟨u, huF, hu0⟩ := huE
    have hn' : n.1 = 0 ∨ n.1 = 3 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] using hn
    have hm' : m.1 = 0 ∨ m.1 = 3 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] using hm
    have hsub0 : ∀ k : Fin isolatedBoundaryRFIF.N, k.1 = 0 →
        isolatedBoundaryRFIF.subinterval k = Icc 0 (1 / 4) := fun k hk ↦ by
      have hk_eq : k = ⟨0, by rw [hN_ib]; omega⟩ := Fin.ext hk
      rw [hk_eq, RFIFData.subinterval_def]
      change Icc (ibX 0) (ibX 1) = _
      simp [ibX]
    have hsub3 : ∀ k : Fin isolatedBoundaryRFIF.N, k.1 = 3 →
        isolatedBoundaryRFIF.subinterval k = Icc (3 / 4) 1 := fun k hk ↦ by
      have hk_eq : k = ⟨3, by rw [hN_ib]; omega⟩ := Fin.ext hk
      rw [hk_eq, RFIFData.subinterval_def]
      change Icc (ibX 3) (ibX 4) = _
      simp [ibX]
    have hdom0 : ∀ k : Fin isolatedBoundaryRFIF.N, k.1 = 0 →
        isolatedBoundaryRFIF.domainInterval k = Icc (1 / 4) 1 := fun k hk ↦ by
      have hk_eq : k = ⟨0, by rw [hN_ib]; omega⟩ := Fin.ext hk
      rw [hk_eq, RFIFData.domainInterval_def]
      change Icc (ibX (ibL 0)) (ibX (ibR 0)) = _
      simp [ibX, ibL, ibR]
    have hdom3 : ∀ k : Fin isolatedBoundaryRFIF.N, k.1 = 3 →
        isolatedBoundaryRFIF.domainInterval k = Icc 0 (3 / 4) := fun k hk ↦ by
      have hk_eq : k = ⟨3, by rw [hN_ib]; omega⟩ := Fin.ext hk
      rw [hk_eq, RFIFData.domainInterval_def]
      change Icc (ibX (ibL 3)) (ibX (ibR 3)) = _
      simp [ibX, ibL, ibR]
    have hL0 : ∀ k : Fin isolatedBoundaryRFIF.N, k.1 = 0 →
        isolatedBoundaryRFIF.L k u = 1 / 3 * u - 1 / 12 := fun k hk ↦ by
      have hk_eq : k = ⟨0, by rw [hN_ib]; omega⟩ := Fin.ext hk
      rw [hk_eq]; change ibA 0 * u + ibB 0 = _; simp [ibA, ibB]; ring
    have hL3 : ∀ k : Fin isolatedBoundaryRFIF.N, k.1 = 3 →
        isolatedBoundaryRFIF.L k u = 1 / 3 * u + 3 / 4 := fun k hk ↦ by
      have hk_eq : k = ⟨3, by rw [hN_ib]; omega⟩ := Fin.ext hk
      rw [hk_eq]; change ibA 3 * u + ibB 3 = _; simp [ibA, ibB]
    rcases hn' with hn0 | hn3 <;> rcases hm' with hm0 | hm3
    · rw [hsub0 m hm0, hdom0 n hn0] at hFD
      have hmem : (0 : ℝ) ∈ Icc (1 / 4 : ℝ) 1 := hFD ⟨by norm_num, by norm_num⟩
      norm_num at hmem
    · rw [hsub3 m hm3] at huF
      rw [hL0 n hn0] at hu0
      have h1 := huF.1; norm_num at h1; linarith
    · rw [hsub0 m hm0] at huF
      rw [hL3 n hn3] at hu0
      have h1 := huF.1; linarith
    · rw [hsub3 m hm3, hdom3 n hn3] at hFD
      have hmem : (1 : ℝ) ∈ Icc (0 : ℝ) (3 / 4) := hFD ⟨by norm_num, by norm_num⟩
      norm_num at hmem

/-- **Case-1 Erratum Counterexample (`RFIF-JLLR-1002.tex:1821`)**:
`exampleRFIF.S 5` ($S_6$) is strictly negative ($-1/2$) on $D_6$, refuting positivity on $D_n$,
while `exampleRFIF.S n x ≠ 0` everywhere on $D_n$. -/
theorem exampleRFIF_S6_neg :
    (∀ x ∈ exampleRFIF.domainInterval 5, exampleRFIF.S 5 x < 0) ∧
      (∀ n : Fin exampleRFIF.N, ∀ x ∈ exampleRFIF.domainInterval n, exampleRFIF.S n x ≠ 0) := by
  refine ⟨fun x _ ↦ ?_, fun n x hx ↦ ?_⟩
  · have hfin5 : (⟨(5 : Fin exampleRFIF.N).1,
        exampleRFIF_N ▸ (5 : Fin exampleRFIF.N).isLt⟩ : Fin 6) = 5 := Fin.ext exampleRFIF_fin5
    rw [exampleRFIF_S_eq, hfin5]
    simp [exS, exSSlope, exSConst]; norm_num
  · rw [exampleRFIF_domainInterval_eq] at hx
    rw [exampleRFIF_S_eq]
    have hn6 : n.1 < 6 := exampleRFIF_N ▸ n.isLt
    have hn_cases : n.1 = 0 ∨ n.1 = 1 ∨ n.1 = 2 ∨ n.1 = 3 ∨ n.1 = 4 ∨ n.1 = 5 := by omega
    rcases hn_cases with hn | hn | hn | hn | hn | hn <;>
      [have hfin : (⟨n.1, exampleRFIF_N ▸ n.isLt⟩ : Fin 6) = 0 := Fin.ext hn;
       have hfin : (⟨n.1, exampleRFIF_N ▸ n.isLt⟩ : Fin 6) = 1 := Fin.ext hn;
       have hfin : (⟨n.1, exampleRFIF_N ▸ n.isLt⟩ : Fin 6) = 2 := Fin.ext hn;
       have hfin : (⟨n.1, exampleRFIF_N ▸ n.isLt⟩ : Fin 6) = 3 := Fin.ext hn;
       have hfin : (⟨n.1, exampleRFIF_N ▸ n.isLt⟩ : Fin 6) = 4 := Fin.ext hn;
       have hfin : (⟨n.1, exampleRFIF_N ▸ n.isLt⟩ : Fin 6) = 5 := Fin.ext hn] <;>
      rw [hfin] at hx ⊢ <;>
      simp [exS, exSSlope, exSConst, exL, exR] at hx ⊢ <;>
      linarith

end ErrataCounterexamples

end ExampleRFIF

end Papers.arxiv_2510_02754
