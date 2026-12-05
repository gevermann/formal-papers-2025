module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansh Nagda, Prasad Raghavendra, "On optimal
   distinguishers for Planted Clique", arXiv:2505.01990, https://arxiv.org/abs/2505.01990.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2505_01990.Defs
public import Papers.arxiv_2505_01990.Prelims
public import Papers.arxiv_2505_01990.VertexResampling
public import Papers.arxiv_2505_01990.PPTSampling
public import Papers.arxiv_2505_01990.PPTReduction

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_01990.Hardcore

/-!
# Analytic and Spectral Applications for Planted Clique

This module proves the analytic, combinatorial, and symmetrization results from Section 6 and
Appendix C of Nagda--Raghavendra (`applications.tex`, `a3.tex`, and the optimality remark in
`intro.tex`):

1. **Exact low-degree advantage for Planted Clique** (`claim:ldlr-exact`, `a3.tex:1-8`,
   `applications.tex:46-48`): exact Fourier formula
   `familyAdv (plantedClique n q) (erdosRenyi n) (lowDegreeGraphs n d) ^ 2 = ∑_{0 < |S| ≤ d}
   q ^ (2 * |V(S)|)` and the sharp asymptotic `(1 + o_n(1)) * k^2 / (√2 * n)` for `k = n^{1/2-β}`.
2. **Exact Rademacher $L_1$ moment via Wallis' product and `claim:linear-symmetric`**
   (`applications.tex:54-67`): exact closed forms for `𝔼[|∑_{i=1}^m ε_i|]`, non-asymptotic Wallis
   upper and lower bounds, and the `√(2/π) * √(1 + 1/m)` bound for degree-1 symmetric functions.
3. **`minVerticesForEdges`, `fact:inclusion`, semigroup law, and data processing**
   (`applications.tex:11, 26-28`): minimal vertex count `d'` for `d + 1` edges, the exact
   eigenspace inclusion `λ_{|·| > p^{d'}}(T^{sym}_p) ⊆ F_{≤ d}`, the semigroup identity
   `permutedVertexResample n p₁ * permutedVertexResample n p₂ = permutedVertexResample n (p₁ * p₂)`,
   relative-density data processing, and low-degree advantage contraction.
4. **Uniform strict PPT vertex-symmetrization and optimality of edge counting**
   (`applications.tex:50`, `intro.tex:96-98`): `symmetrizeDistinguisher` and the matching
   `(1 - o_n(1)) * k^2 / (√π * n)` lower bound for `edgeCountTest`.
-/

public section

namespace Papers.arxiv_2505_01990

open Finset Filter
open Cslib.Probability
open Turing.MultiTapeTM

/-! ### Exact Low-Degree Advantage for Planted Clique (`claim:ldlr-exact`, `a3.tex:1-8`) -/

section LowDegreeAdvantagePlantedClique

/-- Exact squared low-degree advantage of `plantedClique n q` against `erdosRenyi n`
(`a3.tex:1, 3`). -/
theorem familyAdv_plantedClique_lowDegreeGraphs_sq (n d : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    familyAdv (plantedClique n q hq0 hq1) (erdosRenyi n)
        (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ^ 2 =
      ∑ S ∈ (univ : Finset (Finset (Edge n))).filter (fun S ↦ 0 < S.card ∧ S.card ≤ d),
        q ^ (2 * (edgeVertices n S).card) := by
  classical
  let nonEmptySet : Finset (Finset (Edge n)) :=
    univ.filter fun S : Finset (Edge n) ↦ 0 < S.card ∧ S.card ≤ d
  let ℓ := nonEmptySet.card
  let e : Fin ℓ ≃ nonEmptySet :=
    ((Fintype.equivFin nonEmptySet).trans (finCongr (Fintype.card_coe nonEmptySet))).symm
  let basisIdx : Fin (ℓ + 1) → Finset (Edge n) := Fin.cases ∅ (fun i ↦ (e i).1)
  have hbij : Function.Injective basisIdx := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        exfalso
        have hpos : 0 < (e j').1.card := (mem_filter.mp (e j').2).2.1
        simp only [basisIdx, Fin.cases_zero, Fin.cases_succ] at hij
        rw [← hij] at hpos
        simp at hpos
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        exfalso
        have hpos : 0 < (e i').1.card := (mem_filter.mp (e i').2).2.1
        simp only [basisIdx, Fin.cases_zero, Fin.cases_succ] at hij
        rw [hij] at hpos
        simp at hpos
      | succ j' =>
        simp only [basisIdx, Fin.cases_succ] at hij
        exact congrArg Fin.succ (e.injective (Subtype.ext hij))
  have hb0 : graphChi n (basisIdx 0) = 1 := by funext G; simp [basisIdx]
  have horth : IsOrthonormalPMF (erdosRenyi n) (fun j ↦ graphChi n (basisIdx j)) :=
    ⟨fun i ↦ by rw [innerPMF_erdosRenyi_graphChi]; simp,
     fun i j hij ↦ by
       rw [innerPMF_erdosRenyi_graphChi]
       have : basisIdx i ≠ basisIdx j := fun h ↦ hij (hbij h)
       simp [this]⟩
  have hspan : Submodule.span ℝ (Set.range fun j ↦ graphChi n (basisIdx j)) =
      lowDegreeGraphs n d := by
    rw [lowDegreeGraphs]
    congr 1
    ext f
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨basisIdx j, ?_, rfl⟩
      cases j using Fin.cases with
      | zero => simp [basisIdx]
      | succ j' => exact (mem_filter.mp (e j').2).2.2
    · rintro ⟨S, hS, rfl⟩
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · exact ⟨0, by simp [basisIdx, card_eq_zero.mp h0]⟩
      · exact ⟨(e.symm ⟨S, mem_filter.mpr ⟨mem_univ _, hpos, hS⟩⟩).succ, by simp [basisIdx]⟩
  rw [familyAdv_eq_sqrt_sum_sq hb0 horth hspan,
    Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hterm (i : Fin ℓ) :
      expectPMF (plantedClique n q hq0 hq1) (graphChi n (basisIdx i.succ)) ^ 2 =
        q ^ (2 * (edgeVertices n (e i).1).card) := by
    simp only [basisIdx, Fin.cases_succ, expectPMF_plantedClique_graphChi, ← pow_mul, mul_comm 2]
  simp_rw [hterm]
  rw [← Finset.sum_attach nonEmptySet]
  refine sum_bij (fun i _ ↦ e i) (fun _ _ ↦ mem_attach _ _) (fun _ _ _ _ h ↦ e.injective h)
    (fun s _ ↦ ⟨e.symm s, mem_univ _, by simp⟩) (fun _ _ ↦ rfl)

/-- Every nonempty edge subset `S` has `(edgeVertices n S).card ≤ 2 * S.card`. -/
theorem card_edgeVertices_le_two_mul (n : ℕ) (S : Finset (Edge n)) :
    (edgeVertices n S).card ≤ 2 * S.card := by
  classical
  have hsub : edgeVertices n S ⊆ S.biUnion fun e ↦ ({e.1.1, e.1.2} : Finset (Fin n)) := by
    intro v hv
    rw [edgeVertices_eq_biUnion, mem_biUnion] at hv
    exact mem_biUnion.mpr hv
  calc (edgeVertices n S).card
      ≤ (S.biUnion fun e ↦ ({e.1.1, e.1.2} : Finset (Fin n))).card := card_le_card hsub
    _ ≤ ∑ e ∈ S, ({e.1.1, e.1.2} : Finset (Fin n)).card := card_biUnion_le
    _ ≤ ∑ _e ∈ S, 2 := sum_le_sum fun e _ ↦ card_le_two
    _ = 2 * S.card := by simp [mul_comm]

/-- Counting bound: the number of edge subsets `S` with `|V(S)| = v` is at most
`n ^ v * 2 ^ (v.choose 2)`. -/
theorem card_edgeSubsets_with_vertices_le (n v : ℕ) :
    ((univ : Finset (Finset (Edge n))).filter fun S ↦ (edgeVertices n S).card = v).card ≤
      n ^ v * 2 ^ (v.choose 2) := by
  classical
  let edgesOn (V : Finset (Fin n)) : Finset (Edge n) :=
    univ.filter fun e : Edge n ↦ e.1.1 ∈ V ∧ e.1.2 ∈ V
  have hedgesOn_le (V : Finset (Fin n)) : (edgesOn V).card ≤ V.card.choose 2 := by
    have hV : edgeVertices n (edgesOn V) ⊆ V := by
      intro u hu
      rw [edgeVertices_eq_biUnion, mem_biUnion] at hu
      obtain ⟨e, he, hu⟩ := hu
      have heV := (mem_filter.mp he).2
      rcases mem_insert.mp hu with rfl | hu'
      · exact heV.1
      · rw [mem_singleton.mp hu']; exact heV.2
    exact (card_le_choose_two_edgeVertices n (edgesOn V)).trans
      (Nat.choose_le_choose 2 (card_le_card hV))
  have hsub : ((univ : Finset (Finset (Edge n))).filter fun S ↦ (edgeVertices n S).card = v) ⊆
      ((univ : Finset (Fin n)).powersetCard v).biUnion fun V ↦ (edgesOn V).powerset := by
    intro S hS
    have hv : (edgeVertices n S).card = v := (mem_filter.mp hS).2
    refine mem_biUnion.mpr ⟨edgeVertices n S, mem_powersetCard.mpr ⟨subset_univ _, hv⟩, ?_⟩
    rw [mem_powerset]
    intro e he
    exact mem_filter.mpr ⟨mem_univ _, endpoints_mem_edgeVertices he⟩
  have hchoose_le : n.choose v ≤ n ^ v := by
    have h2 : n.choose v ≤ n.descFactorial v := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos v)
    exact h2.trans (Nat.descFactorial_le_pow n v)
  calc ((univ : Finset (Finset (Edge n))).filter fun S ↦ (edgeVertices n S).card = v).card
      ≤ (((univ : Finset (Fin n)).powersetCard v).biUnion fun V ↦ (edgesOn V).powerset).card :=
        card_le_card hsub
    _ ≤ ∑ V ∈ (univ : Finset (Fin n)).powersetCard v, (edgesOn V).powerset.card :=
        card_biUnion_le
    _ ≤ ∑ _V ∈ (univ : Finset (Fin n)).powersetCard v, 2 ^ (v.choose 2) := by
        refine sum_le_sum fun V hV ↦ ?_
        rw [card_powerset]
        exact Nat.pow_le_pow_right (by decide : 0 < 2)
          ((hedgesOn_le V).trans_eq (by rw [(mem_powersetCard.mp hV).2]))
    _ = n.choose v * 2 ^ (v.choose 2) := by
        simp [card_powersetCard]
    _ ≤ n ^ v * 2 ^ (v.choose 2) := Nat.mul_le_mul_right _ hchoose_le

/-- Non-asymptotic sandwich bounds on the squared low-degree advantage of `plantedClique n q`
(`a3.tex:4-8`). -/
theorem familyAdv_plantedClique_lowDegreeGraphs_bounds (n d : ℕ) (hd : 1 ≤ d)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (n.choose 2 : ℝ) * q ^ 4 ≤
      familyAdv (plantedClique n q hq0 hq1) (erdosRenyi n)
        (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ^ 2 ∧
    familyAdv (plantedClique n q hq0 hq1) (erdosRenyi n)
        (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ^ 2 ≤
      (n.choose 2 : ℝ) * q ^ 4 +
        ∑ v ∈ Icc 3 (2 * d), ((2 ^ (v.choose 2) : ℕ) : ℝ) * ((n : ℝ) * q ^ 2) ^ v := by
  classical
  rw [familyAdv_plantedClique_lowDegreeGraphs_sq n d hq0 hq1]
  let S1 : Finset (Finset (Edge n)) := univ.filter fun S : Finset (Edge n) ↦ S.card = 1
  let Sge2 : Finset (Finset (Edge n)) :=
    univ.filter fun S : Finset (Edge n) ↦ 2 ≤ S.card ∧ S.card ≤ d
  have hpart : (univ.filter fun S : Finset (Edge n) ↦ 0 < S.card ∧ S.card ≤ d) = S1 ∪ Sge2 := by
    ext S; simp only [S1, Sge2, mem_union, mem_filter, mem_univ, true_and]; omega
  have hdisj : Disjoint S1 Sge2 := by
    rw [disjoint_left]
    intro S h1 h2
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2.1
    omega
  have hS1_sum : ∑ S ∈ S1, q ^ (2 * (edgeVertices n S).card) = (n.choose 2 : ℝ) * q ^ 4 := by
    have hcard : S1.card = n.choose 2 := by
      have heq : S1 = (univ : Finset (Edge n)).image (fun e ↦ ({e} : Finset (Edge n))) := by
        ext S
        simp only [S1, mem_filter, mem_univ, true_and, mem_image, card_eq_one]
        exact ⟨fun ⟨e, h⟩ ↦ ⟨e, h.symm⟩, fun ⟨e, h⟩ ↦ ⟨e, h.symm⟩⟩
      rw [heq, card_image_of_injective _ singleton_injective, card_univ, card_edge]
    have hval : ∀ S ∈ S1, q ^ (2 * (edgeVertices n S).card) = q ^ 4 := by
      intro S hS
      obtain ⟨e, rfl⟩ := card_eq_one.mp (mem_filter.mp hS).2
      have hv : (edgeVertices n {e}).card = 2 := by
        have h1 : edgeVertices n {e} = {e.1.1, e.1.2} := by
          simp [edgeVertices_eq_biUnion]
        rw [h1, card_pair e.2.ne]
      rw [hv]
    rw [sum_congr rfl hval, sum_const, hcard, nsmul_eq_mul]
  rw [hpart, sum_union hdisj, hS1_sum]
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ pow_nonneg hq0 _)
  · refine add_le_add le_rfl ?_
    have hmap_mem : ∀ S ∈ Sge2, (edgeVertices n S).card ∈ Icc 3 (2 * d) := by
      intro S hS
      have hge2 : 2 ≤ S.card := (mem_filter.mp hS).2.1
      have hled : S.card ≤ d := (mem_filter.mp hS).2.2
      rw [mem_Icc]
      refine ⟨?_, (card_edgeVertices_le_two_mul n S).trans (Nat.mul_le_mul_left 2 hled)⟩
      have hch := hge2.trans (card_le_choose_two_edgeVertices n S)
      by_contra hlt
      have hle2 : (edgeVertices n S).card ≤ 2 := by omega
      have hch2 : (edgeVertices n S).card.choose 2 ≤ (2 : ℕ).choose 2 := Nat.choose_le_choose 2 hle2
      norm_num at hch2
      omega
    have hfib := sum_fiberwise_of_maps_to hmap_mem
      (f := fun S : Finset (Edge n) ↦ q ^ (2 * (edgeVertices n S).card))
    rw [← hfib]
    refine sum_le_sum fun v _ ↦ ?_
    have hconst : ∑ S ∈ Sge2 with (edgeVertices n S).card = v, q ^ (2 * (edgeVertices n S).card) =
        ((Sge2.filter fun S ↦ (edgeVertices n S).card = v).card : ℝ) * q ^ (2 * v) := by
      rw [sum_congr rfl (fun S hS ↦ by rw [(mem_filter.mp hS).2]), sum_const, nsmul_eq_mul]
    rw [hconst]
    have hsub : Sge2.filter (fun S ↦ (edgeVertices n S).card = v) ⊆
        univ.filter fun S : Finset (Edge n) ↦ (edgeVertices n S).card = v := by
      intro S hS; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2⟩
    have hcard_le : ((Sge2.filter fun S ↦ (edgeVertices n S).card = v).card : ℝ) ≤
        ((n ^ v * 2 ^ (v.choose 2) : ℕ) : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_edgeSubsets_with_vertices_le n v)
    calc ((Sge2.filter fun S ↦ (edgeVertices n S).card = v).card : ℝ) * q ^ (2 * v)
        ≤ ((n ^ v * 2 ^ (v.choose 2) : ℕ) : ℝ) * q ^ (2 * v) :=
          mul_le_mul_of_nonneg_right hcard_le (pow_nonneg hq0 _)
      _ = ((2 ^ (v.choose 2) : ℕ) : ℝ) * ((n : ℝ) * q ^ 2) ^ v := by
          push_cast; rw [mul_pow, ← pow_mul]; ring

/-- **Exact asymptotic low-degree advantage for Planted Clique** (`claim:ldlr-exact`,
`applications.tex:46-48`, `a3.tex:1-8`): for any $\beta \in (0, 1/2)$ and constant $d \ge 1$,
with $k = n^{1/2 - \beta}$,
$\mathrm{R}^{(G(n,1/2,k), G(n,1/2))}[\mathcal{F}_{\le d}] / (k^2 / (\sqrt{2}\, n)) \to 1$. -/
theorem claim_ldlr_exact {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) {d : ℕ} (hd : 1 ≤ d) :
    Tendsto
      (fun n : ℕ ↦
        familyAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - β))) (erdosRenyi n)
          (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) /
        (((n : ℝ) ^ ((1 : ℝ) / 2 - β)) ^ 2 / (Real.sqrt 2 * (n : ℝ))))
      atTop (nhds 1) := by
  have hsq_tend : Tendsto
      (fun n : ℕ ↦
        (familyAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - β))) (erdosRenyi n)
          (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) /
        (((n : ℝ) ^ ((1 : ℝ) / 2 - β)) ^ 2 / (Real.sqrt 2 * (n : ℝ)))) ^ 2)
      atTop (nhds 1) := by
    let C : ℝ := 2 * ∑ v ∈ Icc 3 (2 * d), ((2 ^ (v.choose 2) : ℕ) : ℝ)
    have hlo : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ)) atTop (nhds 1) := by
      have hrew : ∀ᶠ n : ℕ in atTop, ((n : ℝ) - 1) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
        field_simp [hnR]
      rw [tendsto_congr' hrew]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hpow0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * β))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * β)).comp tendsto_natCast_atTop_atTop
    have hhi : Tendsto (fun n : ℕ ↦ 1 + C * (n : ℝ) ^ (-(2 * β))) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (hpow0.const_mul C)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      set k : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2 - β)
      set q : ℝ := k / (n : ℝ)
      have hk0 : 0 < k := Real.rpow_pos_of_pos hnR _
      have hkn : k ≤ (n : ℝ) := by
        calc k ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
          _ = (n : ℝ) := Real.rpow_one _
      have hq0 : 0 ≤ q := div_nonneg hk0.le hnR.le
      have hq1 : q ≤ 1 := (div_le_one hnR).mpr hkn
      have hPC := plantedCliqueK_eq (by omega) hk0.le hkn
      rw [hPC, div_pow]
      have hden : (k ^ 2 / (Real.sqrt 2 * (n : ℝ))) ^ 2 = k ^ 4 / (2 * (n : ℝ) ^ 2) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      rw [hden]
      have hden_pos : 0 < k ^ 4 / (2 * (n : ℝ) ^ 2) := by positivity
      rw [le_div_iff₀ hden_pos]
      have hlb := (familyAdv_plantedClique_lowDegreeGraphs_bounds n d hd hq0 hq1).1
      have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
          Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_ofNat]
      have hmatch : ((n : ℝ) - 1) / (n : ℝ) * (k ^ 4 / (2 * (n : ℝ) ^ 2)) =
          (n.choose 2 : ℝ) * q ^ 4 := by
        rw [hch]; dsimp only [q]; field_simp [hnR.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      set k : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2 - β)
      set q : ℝ := k / (n : ℝ)
      have hk0 : 0 < k := Real.rpow_pos_of_pos hnR _
      have hkn : k ≤ (n : ℝ) := by
        calc k ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
          _ = (n : ℝ) := Real.rpow_one _
      have hq0 : 0 ≤ q := div_nonneg hk0.le hnR.le
      have hq1 : q ≤ 1 := (div_le_one hnR).mpr hkn
      have hPC := plantedCliqueK_eq (by omega) hk0.le hkn
      rw [hPC, div_pow]
      have hden : (k ^ 2 / (Real.sqrt 2 * (n : ℝ))) ^ 2 = k ^ 4 / (2 * (n : ℝ) ^ 2) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      rw [hden]
      have hden_pos : 0 < k ^ 4 / (2 * (n : ℝ) ^ 2) := by positivity
      rw [div_le_iff₀ hden_pos]
      have hub := (familyAdv_plantedClique_lowDegreeGraphs_bounds n d hd hq0 hq1).2
      have hnq2 : (n : ℝ) * q ^ 2 = (n : ℝ) ^ (-(2 * β)) := by
        have hk2 : k ^ 2 = (n : ℝ) ^ (1 - 2 * β) := by
          rw [← Real.rpow_natCast k 2, ← Real.rpow_mul hnR.le]
          congr 1; push_cast; ring
        have h1 : (n : ℝ) * q ^ 2 = k ^ 2 / (n : ℝ) := by
          dsimp only [q]; field_simp [hnR.ne']
        rw [h1, hk2, ← Real.rpow_sub_one hnR.ne']
        congr 1; ring
      have hnq2_le1 : (n : ℝ) * q ^ 2 ≤ 1 := by
        rw [hnq2]
        exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
      have hnq2_pos : 0 < (n : ℝ) * q ^ 2 := by rw [hnq2]; exact Real.rpow_pos_of_pos hnR _
      have hch_le : (n.choose 2 : ℝ) * q ^ 4 ≤ k ^ 4 / (2 * (n : ℝ) ^ 2) := by
        have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
          rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
            Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_ofNat]
        rw [hch]; dsimp only [q]
        have : (n : ℝ) * ((n : ℝ) - 1) / 2 * (k / (n : ℝ)) ^ 4 =
            ((n : ℝ) - 1) / (n : ℝ) * (k ^ 4 / (2 * (n : ℝ) ^ 2)) := by
          field_simp [hnR.ne']
        rw [this]
        have hle1 : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := (div_le_one hnR).mpr (by linarith)
        nlinarith
      have htail : ∑ v ∈ Icc 3 (2 * d), ((2 ^ (v.choose 2) : ℕ) : ℝ) * ((n : ℝ) * q ^ 2) ^ v ≤
          C * (n : ℝ) ^ (-(2 * β)) * (k ^ 4 / (2 * (n : ℝ) ^ 2)) := by
        have hpow_le (v : ℕ) (hv : v ∈ Icc 3 (2 * d)) :
            ((n : ℝ) * q ^ 2) ^ v ≤ ((n : ℝ) * q ^ 2) ^ 3 :=
          pow_le_pow_of_le_one hnq2_pos.le hnq2_le1 (mem_Icc.mp hv).1
        have h3eq : ((n : ℝ) * q ^ 2) ^ 3 =
            2 * (n : ℝ) ^ (-(2 * β)) * (k ^ 4 / (2 * (n : ℝ) ^ 2)) := by
          have h2 : ((n : ℝ) * q ^ 2) ^ 2 = k ^ 4 / (n : ℝ) ^ 2 := by
            dsimp only [q]; field_simp [hnR.ne']
          calc ((n : ℝ) * q ^ 2) ^ 3 = ((n : ℝ) * q ^ 2) * ((n : ℝ) * q ^ 2) ^ 2 := by ring
            _ = (n : ℝ) ^ (-(2 * β)) * (k ^ 4 / (n : ℝ) ^ 2) := by rw [h2, hnq2]
            _ = 2 * (n : ℝ) ^ (-(2 * β)) * (k ^ 4 / (2 * (n : ℝ) ^ 2)) := by ring
        calc ∑ v ∈ Icc 3 (2 * d), ((2 ^ (v.choose 2) : ℕ) : ℝ) * ((n : ℝ) * q ^ 2) ^ v
            ≤ ∑ v ∈ Icc 3 (2 * d), ((2 ^ (v.choose 2) : ℕ) : ℝ) * ((n : ℝ) * q ^ 2) ^ 3 :=
              sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hpow_le v hv) (Nat.cast_nonneg _)
          _ = (∑ v ∈ Icc 3 (2 * d), ((2 ^ (v.choose 2) : ℕ) : ℝ)) * ((n : ℝ) * q ^ 2) ^ 3 := by
              rw [sum_mul]
          _ = C * (n : ℝ) ^ (-(2 * β)) * (k ^ 4 / (2 * (n : ℝ) ^ 2)) := by
              rw [h3eq]; simp only [C]; ring
      linarith
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hsq_tend
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum_nn : 0 ≤ familyAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - β))) (erdosRenyi n)
      (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) := by
    have hsupp : (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - β))).support ⊆
        (erdosRenyi n).support := fun _ _ ↦ by simp [erdosRenyi_eq_uniform]
    have h0 : testAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - β))) (erdosRenyi n) 0 = 0 := by
      simp [testAdv_eq_div]
    exact h0 ▸ le_csSup (bddAbove_testAdv_of_support_subset hsupp _)
      ⟨0, (lowDegreeGraphs n d).zero_mem, rfl⟩
  have hden_pos : 0 < ((n : ℝ) ^ ((1 : ℝ) / 2 - β)) ^ 2 / (Real.sqrt 2 * (n : ℝ)) := by
    have := Real.rpow_pos_of_pos hnR ((1 : ℝ) / 2 - β)
    positivity
  exact Real.sqrt_sq (div_nonneg hnum_nn hden_pos.le)

end LowDegreeAdvantagePlantedClique

/-! ### Exact Rademacher $L_1$ Moment via Wallis Product & `claim:linear-symmetric` -/

section RademacherAndLinearSymmetric

/-- Rademacher sum `∑_{i : Fin m} signOfBool (x i)` over `{±1}^m`. -/
@[expose] def rademacherSum (m : ℕ) (x : Fin m → Bool) : ℝ :=
  ∑ i : Fin m, signOfBool (x i)

/-- Relation between `rademacherSum` and Hamming weight:
`rademacherSum m x = 2 * |{i | x i = true}| - m`. -/
theorem rademacherSum_eq_hamming (m : ℕ) (x : Fin m → Bool) :
    rademacherSum m x = 2 * ((univ.filter fun i : Fin m ↦ x i = true).card : ℝ) - (m : ℝ) := by
  classical
  have hpt (i : Fin m) : signOfBool (x i) = (if x i = true then (2 : ℝ) else 0) - 1 := by
    cases x i <;> norm_num [signOfBool_eq_ite]
  simp_rw [rademacherSum, hpt, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm _ (2 : ℝ)]

/-- Number of `x : Fin m → Bool` with exact Hamming weight `j` is `m.choose j`. -/
theorem card_hammingWeight (m j : ℕ) :
    ((univ : Finset (Fin m → Bool)).filter
      fun x ↦ (univ.filter fun i : Fin m ↦ x i = true).card = j).card = m.choose j := by
  classical
  let toSet (x : Fin m → Bool) : Finset (Fin m) := univ.filter fun i ↦ x i = true
  have hinj : Function.Injective toSet := fun x y h ↦ by
    funext i
    have hi : i ∈ toSet x ↔ i ∈ toSet y := by rw [h]
    simp only [toSet, mem_filter, mem_univ, true_and] at hi
    cases hx : x i <;> cases hy : y i <;> simp_all
  have himg : ((univ : Finset (Fin m → Bool)).filter fun x ↦ (toSet x).card = j).image toSet =
      (univ : Finset (Fin m)).powersetCard j := by
    ext s
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hs
      refine ⟨fun i ↦ decide (i ∈ s), ?_, ?_⟩
      · have : toSet (fun i ↦ decide (i ∈ s)) = s := by ext i; simp [toSet]
        rw [this]; exact hs
      · ext i; simp [toSet]
  rw [← card_image_of_injective _ hinj, himg, card_powersetCard, card_univ, Fintype.card_fin]

/-- Telescoping identity for signed binomial coefficients:
for `1 ≤ n` and `j ≤ n`, `(n - 2j) * C(n, j) = n * (C(n - 1, j) - C(n - 1, j - 1))`
(interpreting `C(n - 1, -1) = 0` via `if j = 0 then 0 else ...`). -/
private theorem binomial_telescope_term (n j : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) - 2 * (j : ℝ)) * (n.choose j : ℝ) =
      (n : ℝ) * (((n - 1).choose j : ℝ) - if j = 0 then 0 else ((n - 1).choose (j - 1) : ℝ)) := by
  cases j with
  | zero =>
    simp [Nat.choose_zero_right]
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.add_sub_cancel]
    have hpas : ((m + 1).choose (j + 1) : ℝ) = (m.choose j : ℝ) + (m.choose (j + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ m j
    have habs : ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
      have h1 : (m + 1) * m.choose j = (m + 1).choose (j + 1) * (j + 1) :=
        Nat.add_one_mul_choose_eq m j
      have h2 : ((j + 1 : ℕ) * (m + 1).choose (j + 1) : ℕ) = (m + 1) * m.choose j := by
        linarith
      exact_mod_cast h2
    have h1 : ((m + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) -
        2 * (((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ)) =
        ((m + 1 : ℕ) : ℝ) * ((m.choose (j + 1) : ℝ) - (m.choose j : ℝ)) := by
      rw [habs, hpas]; ring
    linarith

/-- Exact telescoping sum `∑_{j=0}^{r} (n - 2j) * C(n, j) = n * C(n - 1, r)`. -/
private theorem sum_binomial_telescope (n r : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ range (r + 1), ((n : ℝ) - 2 * (j : ℝ)) * (n.choose j : ℝ) =
      (n : ℝ) * ((n - 1).choose r : ℝ) := by
  induction r with
  | zero =>
    simp [Nat.choose_zero_right]
  | succ r ih =>
    rw [sum_range_succ, ih, binomial_telescope_term n (r + 1) hn]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring

/-- Exact $L_1$ moment of an even-length Rademacher sum:
$\mathbb{E}[|\sum_{i=1}^{2k} \varepsilon_i|] = 2k \binom{2k}{k} / 2^{2k}$. -/
theorem expect_abs_rademacherSum_even (k : ℕ) :
    expectPMF (PMF.uniformOfFintype (Fin (2 * k) → Bool)) (fun x ↦ |rademacherSum (2 * k) x|) =
      (2 * (k : ℝ)) * ((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k) := by
  classical
  cases k with
  | zero => simp [rademacherSum]
  | succ k =>
    set m := 2 * (k + 1)
    have hfib := sum_fiberwise_of_maps_to
      (s := (univ : Finset (Fin m → Bool))) (t := range (m + 1))
      (g := fun x ↦ (univ.filter fun i : Fin m ↦ x i = true).card)
      (f := fun x ↦ |rademacherSum m x|)
      (fun x _ ↦ mem_range.mpr (Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))))
    have hsum : ∑ x : Fin m → Bool, |rademacherSum m x| =
        ∑ j ∈ range (m + 1), |(2 * (j : ℝ) - (m : ℝ))| * (m.choose j : ℝ) := by
      rw [← hfib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [sum_congr rfl (fun x hx ↦ by
        rw [rademacherSum_eq_hamming, (mem_filter.mp hx).2]), sum_const, nsmul_eq_mul,
        card_hammingWeight, mul_comm]
    have hsplit : ∑ j ∈ range (m + 1), |2 * (j : ℝ) - (m : ℝ)| * (m.choose j : ℝ) =
        2 * ∑ j ∈ range (k + 1), ((m : ℝ) - 2 * (j : ℝ)) * (m.choose j : ℝ) := by
      have h1 : range (m + 1) = range (k + 1) ∪ (Icc (k + 1) m) := by
        ext j; simp only [mem_range, mem_union, mem_Icc, m]; omega
      have hdisj : Disjoint (range (k + 1)) (Icc (k + 1) m) := by
        rw [disjoint_left]; intro j h1 h2; rw [mem_range] at h1; rw [mem_Icc] at h2; omega
      rw [h1, sum_union hdisj]
      have hL : ∑ j ∈ range (k + 1), |2 * (j : ℝ) - (m : ℝ)| * (m.choose j : ℝ) =
          ∑ j ∈ range (k + 1), ((m : ℝ) - 2 * (j : ℝ)) * (m.choose j : ℝ) := by
        refine sum_congr rfl fun j hj ↦ ?_
        have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hle : 2 * (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 * j ≤ m by omega)
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      have hR : ∑ j ∈ Icc (k + 1) m, |2 * (j : ℝ) - (m : ℝ)| * (m.choose j : ℝ) =
          ∑ j ∈ range (k + 1), ((m : ℝ) - 2 * (j : ℝ)) * (m.choose j : ℝ) := by
        have hmid : Icc (k + 1) m = insert (k + 1) (Icc (k + 2) m) := by
          ext j; simp only [mem_Icc, mem_insert, m]; omega
        rw [hmid, sum_insert (by simp)]
        have hzero : |2 * ((k + 1 : ℕ) : ℝ) - (m : ℝ)| * (m.choose (k + 1) : ℝ) = 0 := by
          have : 2 * ((k + 1 : ℕ) : ℝ) - (m : ℝ) = 0 := by dsimp only [m]; push_cast; ring
          rw [this, abs_zero, zero_mul]
        rw [hzero, zero_add]
        refine sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
        · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
        · intro r hr
          rw [mem_range] at hr
          exact ⟨m - r, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          rw [mem_Icc] at hj
          have hge : (m : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (show m ≤ 2 * j by omega)
          rw [abs_of_nonneg (sub_nonneg.mpr hge), Nat.choose_symm hj.2,
            Nat.cast_sub hj.2]
          ring
      rw [hL, hR]; ring
    have htel := sum_binomial_telescope m k (by omega)
    have hdouble : 2 * ((m - 1).choose k : ℝ) = (m.choose (k + 1) : ℝ) := by
      have hm1 : m - 1 = 2 * k + 1 := by omega
      have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
        simpa [show 2 * k + 1 - k = k + 1 by omega] using this
      have hpas : m.choose (k + 1) = (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) :=
        Nat.choose_succ_succ (2 * k + 1) k
      rw [hm1, hpas, hsym]; push_cast; ring
    rw [expectPMF_eq_sum]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_sum, hsum, hsplit, htel]
    rw [show 2 * ((m : ℝ) * ((m - 1).choose k : ℝ)) =
        (m : ℝ) * (2 * ((m - 1).choose k : ℝ)) by ring, hdouble]
    dsimp only [m]
    push_cast
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ]
    field_simp

/-- Exact $L_1$ moment of an odd-length Rademacher sum:
$\mathbb{E}[|\sum_{i=1}^{2k+1} \varepsilon_i|] = (2k + 1) \binom{2k}{k} / 2^{2k}$. -/
theorem expect_abs_rademacherSum_odd (k : ℕ) :
    expectPMF (PMF.uniformOfFintype (Fin (2 * k + 1) → Bool))
        (fun x ↦ |rademacherSum (2 * k + 1) x|) =
      (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k) := by
  classical
  set m := 2 * k + 1
  have hfib := sum_fiberwise_of_maps_to
    (s := (univ : Finset (Fin m → Bool))) (t := range (m + 1))
    (g := fun x ↦ (univ.filter fun i : Fin m ↦ x i = true).card)
    (f := fun x ↦ |rademacherSum m x|)
    (fun x _ ↦ mem_range.mpr (Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))))
  have hsum : ∑ x : Fin m → Bool, |rademacherSum m x| =
      ∑ j ∈ range (m + 1), |2 * (j : ℝ) - (m : ℝ)| * (m.choose j : ℝ) := by
    rw [← hfib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_congr rfl (fun x hx ↦ by
      rw [rademacherSum_eq_hamming, (mem_filter.mp hx).2]), sum_const, nsmul_eq_mul,
      card_hammingWeight, mul_comm]
  have hsplit : ∑ j ∈ range (m + 1), |2 * (j : ℝ) - (m : ℝ)| * (m.choose j : ℝ) =
      2 * ∑ j ∈ range (k + 1), ((m : ℝ) - 2 * (j : ℝ)) * (m.choose j : ℝ) := by
    have h1 : range (m + 1) = range (k + 1) ∪ Icc (k + 1) m := by
      ext j; simp only [mem_range, mem_union, mem_Icc, m]; omega
    have hdisj : Disjoint (range (k + 1)) (Icc (k + 1) m) := by
      rw [disjoint_left]; intro j h1 h2; rw [mem_range] at h1; rw [mem_Icc] at h2; omega
    rw [h1, sum_union hdisj]
    have hL : ∑ j ∈ range (k + 1), |2 * (j : ℝ) - (m : ℝ)| * (m.choose j : ℝ) =
        ∑ j ∈ range (k + 1), ((m : ℝ) - 2 * (j : ℝ)) * (m.choose j : ℝ) := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hle : 2 * (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 * j ≤ m by omega)
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    have hR : ∑ j ∈ Icc (k + 1) m, |2 * (j : ℝ) - (m : ℝ)| * (m.choose j : ℝ) =
        ∑ j ∈ range (k + 1), ((m : ℝ) - 2 * (j : ℝ)) * (m.choose j : ℝ) := by
      refine sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
      · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
      · intro r hr
        rw [mem_range] at hr
        exact ⟨m - r, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [mem_Icc] at hj
        have hge : (m : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (show m ≤ 2 * j by omega)
        rw [abs_of_nonneg (sub_nonneg.mpr hge), Nat.choose_symm hj.2, Nat.cast_sub hj.2]
        ring
    rw [hL, hR]; ring
  have htel := sum_binomial_telescope m k (by omega)
  rw [expectPMF_eq_sum]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_sum, hsum, hsplit, htel]
  have hm1 : m - 1 = 2 * k := by omega
  rw [hm1]
  dsimp only [m]
  push_cast
  rw [pow_succ]
  field_simp

/-- Exact link between the central binomial probability and Wallis' product `Real.Wallis.W k`:
`((2k).choose k / 2^(2k)) ^ 2 = 1 / ((2k + 1) * W k)`. -/
theorem centralBinom_div_pow_sq_eq_wallis (k : ℕ) :
    (((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 2 =
      1 / ((2 * (k : ℝ) + 1) * Real.Wallis.W k) := by
  rw [Real.Wallis.W_eq_factorial_ratio]
  have hch : ((2 * k).choose k : ℝ) * ((k.factorial : ℝ) ^ 2) = ((2 * k).factorial : ℝ) := by
    have hnat : (2 * k).choose k * (k.factorial * k.factorial) = (2 * k).factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      rwa [show 2 * k - k = k by omega, mul_assoc] at h1
    have hcast : (((2 * k).choose k * (k.factorial * k.factorial) : ℕ) : ℝ) =
        ((2 * k).factorial : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith [show (k.factorial : ℝ) * (k.factorial : ℝ) = (k.factorial : ℝ) ^ 2 by ring]
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2k_ne : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  have h2_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  have h2k1_ne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hch_eq : ((2 * k).choose k : ℝ) = ((2 * k).factorial : ℝ) / (k.factorial : ℝ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hk_ne)]; exact hch
  rw [hch_eq]
  have h4k : (2 : ℝ) ^ (4 * k) = ((2 : ℝ) ^ (2 * k)) ^ 2 := by rw [← pow_mul]; ring_nf
  rw [h4k]
  field_simp [hk_ne, h2k_ne, h2_ne, h2k1_ne]

/-- Non-asymptotic Wallis lower bound on the central binomial probability:
$\sqrt{2 / (\pi (2k + 1))} \le \binom{2k}{k} / 2^{2k}$. -/
theorem sqrt_two_div_pi_le_centralBinom_div_pow (k : ℕ) :
    Real.sqrt (2 / (Real.pi * (2 * (k : ℝ) + 1))) ≤ ((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [centralBinom_div_pow_sq_eq_wallis]
  have hWpos : 0 < Real.Wallis.W k := Real.Wallis.W_pos k
  have hWle : Real.Wallis.W k ≤ Real.pi / 2 := Real.Wallis.W_le k
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2k1 : 0 < 2 * (k : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ (mul_pos hpi h2k1) (mul_pos h2k1 hWpos)]
  nlinarith

/-- Non-asymptotic Wallis upper bound on the Rademacher $L_1$ moment for all `m : ℕ`:
$\mathbb{E}[|\sum_{i=1}^m \varepsilon_i|] \le \sqrt{2 / \pi} \cdot \sqrt{m + 1}$. -/
theorem expect_abs_rademacherSum_le (m : ℕ) :
    expectPMF (PMF.uniformOfFintype (Fin m → Bool)) (fun x ↦ |rademacherSum m x|) ≤
      Real.sqrt (2 / Real.pi) * Real.sqrt ((m : ℝ) + 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, expect_abs_rademacherSum_even]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_div_assoc,
      mul_pow, centralBinom_div_pow_sq_eq_wallis]
    have hWpos : 0 < Real.Wallis.W k := Real.Wallis.W_pos k
    have hleW : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) * (Real.pi / 2) ≤ Real.Wallis.W k :=
      Real.Wallis.le_W k
    have hden_pos : 0 < (2 * (k : ℝ) + 1) * Real.Wallis.W k := by positivity
    rw [mul_one_div, div_le_iff₀ hden_pos]
    have h1 : (2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2) * (Real.pi / 2) ≤
        (2 * (k : ℝ) + 1) * Real.Wallis.W k := by
      calc (2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2) * (Real.pi / 2)
          = (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) * (Real.pi / 2)) := by
            ring
        _ ≤ (2 * (k : ℝ) + 1) * Real.Wallis.W k := mul_le_mul_of_nonneg_left hleW (by positivity)
    have h2 : (2 / Real.pi) * ((2 * (k : ℝ) + 1) * Real.Wallis.W k) ≥
        (2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / Real.pi)
      have hsimp : 2 / Real.pi * ((2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2) * (Real.pi / 2)) =
          (2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2) := by
        field_simp [hpi.ne']
      linarith
    have h3 : (2 * (k : ℝ)) ^ 2 ≤
        ((2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2)) * (2 * (k : ℝ) + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * (k : ℝ) + 2)]
      nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
    push_cast
    calc (2 * (k : ℝ)) ^ 2
        ≤ ((2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2)) * (2 * (k : ℝ) + 1) := h3
      _ ≤ (2 / Real.pi * ((2 * (k : ℝ) + 1) * Real.Wallis.W k)) * (2 * (k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 / Real.pi * (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) * Real.Wallis.W k) := by ring
  · rw [expect_abs_rademacherSum_odd]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_div_assoc,
      mul_pow, centralBinom_div_pow_sq_eq_wallis]
    have hWpos : 0 < Real.Wallis.W k := Real.Wallis.W_pos k
    have hleW : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) * (Real.pi / 2) ≤ Real.Wallis.W k :=
      Real.Wallis.le_W k
    have hden_pos : 0 < (2 * (k : ℝ) + 1) * Real.Wallis.W k := by positivity
    rw [mul_one_div, div_le_iff₀ hden_pos]
    have hsimp : (2 / Real.pi) * (2 * (k : ℝ) + 2) *
          ((2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) * (Real.pi / 2))) =
        (2 * (k : ℝ) + 1) ^ 2 := by
      field_simp [hpi.ne', (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 2).ne']
    have hstep := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hleW (by positivity : 0 ≤ 2 * (k : ℝ) + 1))
      (by positivity : 0 ≤ 2 / Real.pi * (2 * (k : ℝ) + 2))
    push_cast
    linarith

/-- **Degree-1 symmetric hypercube bound** (`claim:linear-symmetric`, `applications.tex:54-67`):
if $p : \{\pm 1\}^\iota \to [-1, 1]$ has equal degree-1 Fourier coefficients across all
$m = |\iota| > 0$ coordinates, then its degree-1 part $p_{=1}$ satisfies
$\|p_{=1}\|_{2, \mathrm{Unif}} \le \sqrt{2/\pi} \cdot \sqrt{1 + 1/m}$. -/
theorem claim_linear_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : 0 < Fintype.card ι)
    {p : (ι → Bool) → ℝ} (hp : ∀ x, |p x| ≤ 1)
    (hsym : ∀ i j : ι,
      innerPMF (PMF.uniformOfFintype (ι → Bool)) p (fun x ↦ signOfBool (x i)) =
        innerPMF (PMF.uniformOfFintype (ι → Bool)) p (fun x ↦ signOfBool (x j))) :
    l2NormPMF (PMF.uniformOfFintype (ι → Bool))
        (fun x ↦ ∑ i : ι,
          innerPMF (PMF.uniformOfFintype (ι → Bool)) p (fun y ↦ signOfBool (y i)) *
            signOfBool (x i)) ≤
      Real.sqrt (2 / Real.pi) * Real.sqrt (1 + 1 / (Fintype.card ι : ℝ)) := by
  classical
  set m := Fintype.card ι
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hι
  let e : ι ≃ Fin m := Fintype.equivFin ι
  let i₀ : ι := e.symm ⟨0, hι⟩
  set c : ℝ := innerPMF (PMF.uniformOfFintype (ι → Bool)) p (fun x ↦ signOfBool (x i₀))
  have hc_eq (i : ι) :
      innerPMF (PMF.uniformOfFintype (ι → Bool)) p (fun x ↦ signOfBool (x i)) = c :=
    hsym i i₀
  -- Step 1: Parseval `‖p_{=1}‖_2 = √m * |c|`.
  have hnorm : l2NormPMF (PMF.uniformOfFintype (ι → Bool))
        (fun x ↦ ∑ i : ι,
          innerPMF (PMF.uniformOfFintype (ι → Bool)) p (fun y ↦ signOfBool (y i)) *
            signOfBool (x i)) =
      Real.sqrt (m : ℝ) * |c| := by
    have horth : ∀ i j : ι,
        expectPMF (PMF.uniformOfFintype (ι → Bool)) (fun x ↦ signOfBool (x i) * signOfBool (x j)) =
          if i = j then 1 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [signOfBool_mul_self, expectPMF_const, ↓reduceIte]
      · simp only [hij, ↓reduceIte]
        let flip (x : ι → Bool) : ι → Bool := Function.update x i (!x i)
        have hinv : Function.Involutive flip := fun x ↦ by
          funext k
          by_cases hk : k = i
          · subst hk; simp [flip]
          · simp [flip, hk]
        have hsum : ∑ x : ι → Bool, signOfBool (x i) * signOfBool (x j) =
            ∑ x : ι → Bool, -(signOfBool (x i) * signOfBool (x j)) := by
          refine sum_bij (fun x _ ↦ flip x) (fun _ _ ↦ mem_univ _)
            (fun _ _ _ _ h ↦ hinv.injective h)
            (fun y _ ↦ ⟨flip y, mem_univ _, hinv y⟩) fun x _ ↦ ?_
          have h1 : signOfBool (flip x i) = -signOfBool (x i) := by
            simp only [flip, Function.update_self]; cases x i <;> simp [signOfBool_eq_ite]
          have h2 : flip x j = x j := Function.update_of_ne (Ne.symm hij) _ x
          rw [h1, h2]; ring
        rw [sum_neg_distrib] at hsum
        have h0 : ∑ x : ι → Bool, signOfBool (x i) * signOfBool (x j) = 0 := by linarith
        rw [expectPMF_eq_sum]
        simp [PMF.uniformOfFintype_apply, ← mul_sum, h0]
    have hsq : expectPMF (PMF.uniformOfFintype (ι → Bool))
          (fun x ↦ (∑ i : ι,
            innerPMF (PMF.uniformOfFintype (ι → Bool)) p (fun y ↦ signOfBool (y i)) *
              signOfBool (x i)) ^ 2) =
        (m : ℝ) * c ^ 2 := by
      simp_rw [hc_eq, ← mul_sum, mul_pow, expectPMF_const_mul, sq, sum_mul, mul_sum,
        expectPMF_sum, horth]
      simp [m, mul_comm]
    rw [l2NormPMF_eq_sqrt, hsq, Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq_eq_abs]
  -- Step 2: `|c| ≤ (1 / m) * E[|∑ signOfBool (x i)|]`.
  have hc_le : |c| ≤ (1 / (m : ℝ)) *
      expectPMF (PMF.uniformOfFintype (Fin m → Bool)) (fun x ↦ |rademacherSum m x|) := by
    have hsum_c : (m : ℝ) * c =
        expectPMF (PMF.uniformOfFintype (ι → Bool)) (fun x ↦ p x * ∑ i : ι, signOfBool (x i)) := by
      have h1 : (m : ℝ) * c = ∑ i : ι,
          innerPMF (PMF.uniformOfFintype (ι → Bool)) p (fun x ↦ signOfBool (x i)) := by
        simp_rw [hc_eq, sum_const, card_univ, nsmul_eq_mul]; rfl
      rw [h1]
      simp_rw [innerPMF_eq_expectPMF, mul_sum, expectPMF_sum]
    have htransfer : expectPMF (PMF.uniformOfFintype (ι → Bool))
          (fun x ↦ |∑ i : ι, signOfBool (x i)|) =
        expectPMF (PMF.uniformOfFintype (Fin m → Bool)) (fun x ↦ |rademacherSum m x|) := by
      rw [expectPMF_eq_sum, expectPMF_eq_sum]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← mul_sum, ← mul_sum]
      congr 1
      refine sum_bij (fun x _ j ↦ x (e.symm j)) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
      · intro x y _ _ h
        funext i
        have := congrFun h (e i)
        simpa using this
      · intro y _
        exact ⟨fun i ↦ y (e i), mem_univ _, by funext j; simp⟩
      · intro x _
        congr 1
        rw [rademacherSum]
        exact sum_bij (fun i _ ↦ e i) (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ e.injective h)
          (fun j _ ↦ ⟨e.symm j, mem_univ _, by simp⟩) (fun i _ ↦ by simp)
    have habs_le : |(m : ℝ) * c| ≤
        expectPMF (PMF.uniformOfFintype (Fin m → Bool)) (fun x ↦ |rademacherSum m x|) := by
      rw [hsum_c, ← htransfer]
      refine (abs_expectPMF_le _ _).trans (expectPMF_mono _ fun x ↦ ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hp x)
    rw [abs_mul, abs_of_pos hm_pos] at habs_le
    rw [one_div_mul_eq_div, le_div_iff₀' hm_pos]
    exact habs_le
  -- Step 3: Combine with `expect_abs_rademacherSum_le`.
  rw [hnorm]
  calc Real.sqrt (m : ℝ) * |c|
      ≤ Real.sqrt (m : ℝ) * ((1 / (m : ℝ)) *
          (Real.sqrt (2 / Real.pi) * Real.sqrt ((m : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left
          (hc_le.trans (mul_le_mul_of_nonneg_left (expect_abs_rademacherSum_le m) (by positivity)))
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 / Real.pi) * Real.sqrt (1 + 1 / (m : ℝ)) := by
        have hsq_eq : Real.sqrt (m : ℝ) * (1 / (m : ℝ)) * Real.sqrt ((m : ℝ) + 1) =
            Real.sqrt (1 + 1 / (m : ℝ)) := by
          symm
          refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
          rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt (by positivity)]
          field_simp [hm_pos.ne']
        calc Real.sqrt (m : ℝ) * ((1 / (m : ℝ)) *
              (Real.sqrt (2 / Real.pi) * Real.sqrt ((m : ℝ) + 1)))
            = Real.sqrt (2 / Real.pi) *
                (Real.sqrt (m : ℝ) * (1 / (m : ℝ)) * Real.sqrt ((m : ℝ) + 1)) := by ring
          _ = Real.sqrt (2 / Real.pi) * Real.sqrt (1 + 1 / (m : ℝ)) := by rw [hsq_eq]

/-- Degree-1 variance bound for any $S_n$-symmetric bounded graph function
(`applications.tex:68`): for $n \ge 2$ and $f : \mathrm{GraphBits}\ n \to [-1, 1]$ vertex-symmetric,
$\sqrt{\mathrm{Var}_{G(n, 1/2)}(\Pi_{\mathcal{F}_{\le 1}} f)} \le \sqrt{2/\pi} \cdot
\sqrt{1 + 1/\binom{n}{2}}$. -/
theorem sqrt_var_proj_deg1_le_of_vertexSymmetric {n : ℕ} (hn : 2 ≤ n) {f : GraphBits n → ℝ}
    (hf : ∀ G, |f G| ≤ 1) (hsym : IsVertexSymmetric f) :
    Real.sqrt (varPMF (erdosRenyi n)
        (projOntoBasis (erdosRenyi n) (lowDegTractableBasis n 1).basis f)) ≤
      Real.sqrt (2 / Real.pi) * Real.sqrt (1 + 1 / ((n.choose 2 : ℕ) : ℝ)) := by
  classical
  have hcardE : 0 < Fintype.card (Edge n) := by
    rw [card_edge, Nat.choose_two_right]
    have h1 : 1 ≤ n - 1 := by omega
    have : 2 ≤ n * (n - 1) := by nlinarith
    omega
  have hedge_sym (e₁ e₂ : Edge n) :
      innerPMF (erdosRenyi n) f (fun G ↦ signOfBool (G e₁)) =
        innerPMF (erdosRenyi n) f (fun G ↦ signOfBool (G e₂)) := by
    -- Construct a vertex permutation `π` sending `{e₁.1.1, e₁.1.2}` to `{e₂.1.1, e₂.1.2}`.
    let π₁ : Equiv.Perm (Fin n) := Equiv.swap e₁.1.1 e₂.1.1
    let π₂ : Equiv.Perm (Fin n) := Equiv.swap (π₁ e₁.1.2) e₂.1.2
    let π : Equiv.Perm (Fin n) := π₂ * π₁
    have hπ1 : π e₁.1.1 = e₂.1.1 := by
      simp only [π, Equiv.Perm.mul_apply, π₁, π₂, Equiv.swap_apply_left]
      have hne1 : e₂.1.1 ≠ π₁ e₁.1.2 := by
        intro h
        have h1 : π₁ e₁.1.1 = π₁ e₁.1.2 := by
          rw [← h]; simp [π₁]
        exact e₁.2.ne (π₁.injective h1)
      have hne2 : e₂.1.1 ≠ e₂.1.2 := e₂.2.ne
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    have hπ2 : π e₁.1.2 = e₂.1.2 := by
      simp only [π, Equiv.Perm.mul_apply, π₂, Equiv.swap_apply_left]
    have hpe : permuteEdge π e₁ = e₂ := by
      rw [permuteEdge_eq_ite]
      split_ifs with h
      · exact Subtype.ext (Prod.ext hπ1 hπ2)
      · exfalso; exact h (by rw [hπ1, hπ2]; exact e₂.2)
    have hpe_inv : permuteEdge π⁻¹ e₂ = e₁ := by
      rw [← hpe, permuteEdge_symm]
    rw [innerPMF_eq_expectPMF, innerPMF_eq_expectPMF, expectPMF_eq_sum, expectPMF_eq_sum]
    refine sum_bij (fun G _ ↦ permuteGraph π G) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ (permuteGraphEquiv π).injective h)
      (fun G _ ↦ ⟨permuteGraph π⁻¹ G, mem_univ _, (permuteGraphEquiv π).apply_symm_apply G⟩) ?_
    intro G _
    simp only [erdosRenyi_eq_uniform, PMF.uniformOfFintype_apply, hsym π G, permuteGraph_eq_comp,
      hpe_inv]
  have hlin := claim_linear_symmetric hcardE hf hedge_sym
  -- Show `varPMF N (projOntoBasis N (lowDegTractableBasis n 1).basis f) = ‖f_{=1}‖_2^2`.
  let hV := lowDegTractableBasis n 1
  have hmul (c₁ c₂ : ℝ) (u v : GraphBits n → ℝ) :
      expectPMF (erdosRenyi n) (fun G ↦ (c₁ * u G) * (c₂ * v G)) =
        (c₁ * c₂) * innerPMF (erdosRenyi n) u v := by
    rw [innerPMF_eq_expectPMF, ← expectPMF_const_mul]
    congr 1; funext G; ring
  have hproj_var : varPMF (erdosRenyi n) (projOntoBasis (erdosRenyi n) hV.basis f) =
      ∑ i : Fin hV.dim, innerPMF (erdosRenyi n) f (hV.basis i.succ) ^ 2 := by
    have horth := hV.orthonormal
    have h0 := hV.basis_zero
    have hmean : expectPMF (erdosRenyi n) (projOntoBasis (erdosRenyi n) hV.basis f) =
        innerPMF (erdosRenyi n) f (hV.basis 0) := by
      rw [show projOntoBasis (erdosRenyi n) hV.basis f =
            fun x ↦ ∑ i, innerPMF (erdosRenyi n) f (hV.basis i) * hV.basis i x
          from funext (projOntoBasis_eq_sum _ _ _)]
      rw [expectPMF_sum, Fin.sum_univ_succ]
      have hzero : ∑ i : Fin hV.dim, expectPMF (erdosRenyi n)
            (fun G ↦ innerPMF (erdosRenyi n) f (hV.basis i.succ) * hV.basis i.succ G) = 0 := by
        refine sum_eq_zero fun i _ ↦ ?_
        rw [expectPMF_const_mul]
        have hi := horth.2 i.succ 0 (Fin.succ_ne_zero i)
        rw [h0, innerPMF_eq_expectPMF] at hi
        simp only [mul_one] at hi
        rw [hi, mul_zero]
      rw [hzero, add_zero, expectPMF_const_mul, h0]
      simp
    have hdiff (G : GraphBits n) : projOntoBasis (erdosRenyi n) hV.basis f G -
          expectPMF (erdosRenyi n) (projOntoBasis (erdosRenyi n) hV.basis f) =
        ∑ i : Fin hV.dim, innerPMF (erdosRenyi n) f (hV.basis i.succ) * hV.basis i.succ G := by
      rw [hmean, projOntoBasis_eq_sum, Fin.sum_univ_succ, h0]
      simp
    rw [varPMF_eq_expectPMF]
    simp_rw [hdiff, sq, sum_mul, mul_sum, expectPMF_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [hmul, horth.1 i.succ, mul_one]
    · intro j _ hji
      rw [hmul, horth.2 i.succ j.succ (fun h ↦ hji (Fin.succ_injective _ h).symm), mul_zero]
    · intro h; exact False.elim (h (mem_univ _))
  have hnorm_eq : l2NormPMF (erdosRenyi n)
        (fun G ↦ ∑ e : Edge n,
          innerPMF (erdosRenyi n) f (fun H ↦ signOfBool (H e)) * signOfBool (G e)) ^ 2 =
      ∑ i : Fin hV.dim, innerPMF (erdosRenyi n) f (hV.basis i.succ) ^ 2 := by
    have hchi_eq (e' : Edge n) : (fun H : GraphBits n ↦ signOfBool (H e')) = graphChi n {e'} := by
      funext H; simp [graphChi_eq_prod]
    have hL : l2NormPMF (erdosRenyi n)
          (fun G ↦ ∑ e : Edge n,
            innerPMF (erdosRenyi n) f (fun H ↦ signOfBool (H e)) * signOfBool (G e)) ^ 2 =
        ∑ e : Edge n, innerPMF (erdosRenyi n) f (graphChi n {e}) ^ 2 := by
      rw [l2NormPMF_sq]
      simp_rw [sq, sum_mul, mul_sum, expectPMF_sum]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_eq_single e]
      · rw [hmul, hchi_eq e, innerPMF_erdosRenyi_graphChi]; simp
      · intro e' _ he'
        have hne : ({e} : Finset (Edge n)) ≠ {e'} := fun h ↦ he' (singleton_injective h).symm
        rw [hmul, hchi_eq e, hchi_eq e', innerPMF_erdosRenyi_graphChi]; simp [hne]
      · intro h; exact False.elim (h (mem_univ _))
    rw [hL]
    -- Both sides equal `varPMF (erdosRenyi n) (projOntoBasis ...)` since both span `F_{≤ 1}`.
    have hparseval : ∑ e : Edge n, innerPMF (erdosRenyi n) f (graphChi n {e}) ^ 2 +
        innerPMF (erdosRenyi n) f (graphChi n ∅) ^ 2 =
      ∑ i : Fin hV.dim, innerPMF (erdosRenyi n) f (hV.basis i.succ) ^ 2 +
        innerPMF (erdosRenyi n) f (hV.basis 0) ^ 2 := by
      have hbasis_eq (G : GraphBits n) :
          projOntoBasis (erdosRenyi n) hV.basis f G =
            innerPMF (erdosRenyi n) f (graphChi n ∅) * graphChi n ∅ G +
              ∑ e : Edge n, innerPMF (erdosRenyi n) f (graphChi n {e}) * graphChi n {e} G := by
        let g₁ := projOntoBasis (erdosRenyi n) hV.basis f
        let g₂ : GraphBits n → ℝ := fun H ↦
          innerPMF (erdosRenyi n) f (graphChi n ∅) * graphChi n ∅ H +
            ∑ e : Edge n, innerPMF (erdosRenyi n) f (graphChi n {e}) * graphChi n {e} H
        have hg₁_mem : g₁ ∈ lowDegreeGraphs n 1 := by
          have hg₁_eq : g₁ = ∑ j : Fin (hV.dim + 1),
              innerPMF (erdosRenyi n) f (hV.basis j) • hV.basis j := by
            funext H; simp [g₁, projOntoBasis_eq_sum, Finset.sum_apply]
          have hmem : g₁ ∈ Submodule.span ℝ (Set.range hV.basis) := by
            rw [hg₁_eq]
            exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,
              rfl⟩)
          exact hV.span_eq ▸ hmem
        have hg₂_mem : g₂ ∈ lowDegreeGraphs n 1 := by
          have hg₂_eq : g₂ = innerPMF (erdosRenyi n) f (graphChi n ∅) • graphChi n ∅ +
              ∑ e : Edge n, innerPMF (erdosRenyi n) f (graphChi n {e}) • graphChi n {e} := by
            funext H; simp [g₂, Finset.sum_apply]
          rw [hg₂_eq]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, by simp,
            rfl⟩))
            (Submodule.sum_mem _ fun e _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨{e}, by simp, rfl⟩))
        have hdiff_mem : g₁ - g₂ ∈ lowDegreeGraphs n 1 := Submodule.sub_mem _ hg₁_mem hg₂_mem
        have hg₁_ip : ∀ h ∈ lowDegreeGraphs n 1,
            innerPMF (erdosRenyi n) g₁ h = innerPMF (erdosRenyi n) f h := by
          intro h hh
          rw [← hV.span_eq] at hh
          induction hh using Submodule.span_induction with
          | mem u hu =>
            obtain ⟨k, rfl⟩ := hu
            rw [innerPMF_eq_expectPMF]
            unfold g₁; simp_rw [projOntoBasis_eq_sum]
            simp_rw [sum_mul, expectPMF_sum, mul_assoc, expectPMF_const_mul]
            rw [Finset.sum_eq_single k]
            · rw [← innerPMF_eq_expectPMF, hV.orthonormal.1 k, mul_one]
            · intro j _ hjk
              rw [← innerPMF_eq_expectPMF, hV.orthonormal.2 j k hjk, mul_zero]
            · intro hm; exact False.elim (hm (mem_univ k))
          | zero => simp [innerPMF_eq_expectPMF]
          | add u v _ _ hu hv =>
            simp only [innerPMF_eq_expectPMF, Pi.add_apply, mul_add, expectPMF_add] at hu hv ⊢
            linarith
          | smul a u _ hu =>
            simp only [innerPMF_eq_expectPMF, Pi.smul_apply, smul_eq_mul] at hu ⊢
            have hL1 : expectPMF (erdosRenyi n) (fun x ↦ g₁ x * (a * u x)) =
                a * expectPMF (erdosRenyi n) (fun x ↦ g₁ x * u x) := by
              rw [← expectPMF_const_mul]; congr 1; funext x; ring
            have hR1 : expectPMF (erdosRenyi n) (fun x ↦ f x * (a * u x)) =
                a * expectPMF (erdosRenyi n) (fun x ↦ f x * u x) := by
              rw [← expectPMF_const_mul]; congr 1; funext x; ring
            rw [hL1, hR1, hu]
        have hg₂_ip : ∀ h ∈ lowDegreeGraphs n 1,
            innerPMF (erdosRenyi n) g₂ h = innerPMF (erdosRenyi n) f h := by
          intro h hh
          rw [lowDegreeGraphs_eq_span] at hh
          induction hh using Submodule.span_induction with
          | mem u hu =>
            obtain ⟨S, hS, rfl⟩ := hu
            have hSle : S.card ≤ 1 := hS
            rcases Nat.eq_zero_or_pos S.card with h0 | hpos
            · have hSe : S = ∅ := card_eq_zero.mp h0
              subst hSe
              rw [innerPMF_eq_expectPMF]
              simp only [g₂, add_mul, sum_mul, expectPMF_add, expectPMF_sum, mul_assoc,
                expectPMF_const_mul]
              change innerPMF (erdosRenyi n) f (graphChi n ∅) *
                  innerPMF (erdosRenyi n) (graphChi n ∅) (graphChi n ∅) +
                ∑ e : Edge n, innerPMF (erdosRenyi n) f (graphChi n {e}) *
                  innerPMF (erdosRenyi n) (graphChi n {e}) (graphChi n ∅) = _
              simp_rw [innerPMF_erdosRenyi_graphChi]
              simp
            · have h1 : S.card = 1 := by omega
              obtain ⟨e₀, rfl⟩ := card_eq_one.mp h1
              rw [innerPMF_eq_expectPMF]
              simp only [g₂, add_mul, sum_mul, expectPMF_add, expectPMF_sum, mul_assoc,
                expectPMF_const_mul]
              change innerPMF (erdosRenyi n) f (graphChi n ∅) *
                  innerPMF (erdosRenyi n) (graphChi n ∅) (graphChi n {e₀}) +
                ∑ e : Edge n, innerPMF (erdosRenyi n) f (graphChi n {e}) *
                  innerPMF (erdosRenyi n) (graphChi n {e}) (graphChi n {e₀}) = _
              simp_rw [innerPMF_erdosRenyi_graphChi]
              rw [Finset.sum_eq_single e₀]
              · simp
              · intro e' _ he'
                have hne : ({e'} : Finset (Edge n)) ≠ {e₀} :=
                  fun h ↦ he' (singleton_injective h)
                simp [hne]
              · intro hm; exact False.elim (hm (mem_univ e₀))
          | zero => simp [innerPMF_eq_expectPMF]
          | add u v _ _ hu hv =>
            simp only [innerPMF_eq_expectPMF, Pi.add_apply, mul_add, expectPMF_add] at hu hv ⊢
            linarith
          | smul a u _ hu =>
            simp only [innerPMF_eq_expectPMF, Pi.smul_apply, smul_eq_mul] at hu ⊢
            have hL1 : expectPMF (erdosRenyi n) (fun x ↦ g₂ x * (a * u x)) =
                a * expectPMF (erdosRenyi n) (fun x ↦ g₂ x * u x) := by
              rw [← expectPMF_const_mul]; congr 1; funext x; ring
            have hR1 : expectPMF (erdosRenyi n) (fun x ↦ f x * (a * u x)) =
                a * expectPMF (erdosRenyi n) (fun x ↦ f x * u x) := by
              rw [← expectPMF_const_mul]; congr 1; funext x; ring
            rw [hL1, hR1, hu]
        have horth_diff (h : GraphBits n → ℝ) (hh : h ∈ lowDegreeGraphs n 1) :
            innerPMF (erdosRenyi n) (g₁ - g₂) h = 0 := by
          rw [innerPMF_eq_expectPMF]
          simp only [Pi.sub_apply, sub_mul, expectPMF_sub]
          change innerPMF (erdosRenyi n) g₁ h - innerPMF (erdosRenyi n) g₂ h = 0
          rw [hg₁_ip h hh, hg₂_ip h hh, sub_self]
        have h0 := horth_diff (g₁ - g₂) hdiff_mem
        rw [innerPMF_eq_expectPMF] at h0
        have hpt : (g₁ - g₂) G = 0 := by
          have hle : ((erdosRenyi n) G).toReal * ((g₁ - g₂) G * (g₁ - g₂) G) ≤
              expectPMF (erdosRenyi n) fun H ↦ (g₁ - g₂) H * (g₁ - g₂) H :=
            single_le_sum (fun H _ ↦ mul_nonneg ENNReal.toReal_nonneg (mul_self_nonneg _))
              (mem_univ G)
          have hpos : 0 < ((erdosRenyi n) G).toReal := by
            simp [erdosRenyi_eq_uniform]
          have hsq0 : (g₁ - g₂) G * (g₁ - g₂) G = 0 := by nlinarith [mul_self_nonneg ((g₁ - g₂) G)]
          exact mul_self_eq_zero.mp hsq0
        have : g₁ G - g₂ G = 0 := hpt
        linarith
      have hsq_eq : expectPMF (erdosRenyi n)
        (fun G ↦ projOntoBasis (erdosRenyi n) hV.basis f G ^ 2) =
          expectPMF (erdosRenyi n) (fun G ↦
            (innerPMF (erdosRenyi n) f (graphChi n ∅) * graphChi n ∅ G +
              ∑ e : Edge n,
                innerPMF (erdosRenyi n) f (graphChi n {e}) * graphChi n {e} G) ^ 2) := by
        congr 1; funext G; rw [hbasis_eq G]
      have hL2 := expectPMF_sq_projOntoBasis hV.orthonormal f
      rw [Fin.sum_univ_succ] at hL2
      rw [hL2] at hsq_eq
      have hR2 : expectPMF (erdosRenyi n) (fun G ↦
            (innerPMF (erdosRenyi n) f (graphChi n ∅) * graphChi n ∅ G +
              ∑ e : Edge n, innerPMF (erdosRenyi n) f (graphChi n {e}) * graphChi n {e} G) ^ 2) =
          ∑ e : Edge n, innerPMF (erdosRenyi n) f (graphChi n {e}) ^ 2 +
            innerPMF (erdosRenyi n) f (graphChi n ∅) ^ 2 := by
        have hcross : expectPMF (erdosRenyi n) (fun G ↦
            (innerPMF (erdosRenyi n) f (graphChi n ∅) * graphChi n ∅ G) *
              (∑ e : Edge n, innerPMF (erdosRenyi n) f (graphChi n {e}) * graphChi n {e} G)) =
                0 := by
          simp_rw [mul_sum, expectPMF_sum]
          refine sum_eq_zero fun e _ ↦ ?_
          rw [hmul, innerPMF_erdosRenyi_graphChi]; simp
        have hpt (G : GraphBits n) :
            (innerPMF (erdosRenyi n) f (graphChi n ∅) * graphChi n ∅ G +
              ∑ e : Edge n, innerPMF (erdosRenyi n) f (graphChi n {e}) * graphChi n {e} G) ^ 2 =
            innerPMF (erdosRenyi n) f (graphChi n ∅) ^ 2 +
              2 * ((innerPMF (erdosRenyi n) f (graphChi n ∅) * graphChi n ∅ G) *
                (∑ e : Edge n, innerPMF (erdosRenyi n) f (graphChi n {e}) * graphChi n {e} G)) +
              (∑ e : Edge n,
                innerPMF (erdosRenyi n) f (graphChi n {e}) * graphChi n {e} G) ^ 2 := by
          have : graphChi n ∅ G = 1 := by simp [graphChi_eq_prod]
          rw [this]; ring
        simp_rw [hpt, expectPMF_add, expectPMF_const, expectPMF_const_mul, hcross, mul_zero,
          add_zero]
        have hdeg1_sq : expectPMF (erdosRenyi n)
              (fun G ↦ (∑ e : Edge n,
                innerPMF (erdosRenyi n) f (graphChi n {e}) * graphChi n {e} G) ^ 2) =
            ∑ e : Edge n, innerPMF (erdosRenyi n) f (graphChi n {e}) ^ 2 := by
          rw [← hL, l2NormPMF_sq]
          congr 1; funext G; congr 1
          refine sum_congr rfl fun e _ ↦ ?_
          rw [hchi_eq e]; simp [graphChi_eq_prod]
        rw [hdeg1_sq, add_comm]
      linarith
    have h0eq : innerPMF (erdosRenyi n) f (graphChi n ∅) =
      innerPMF (erdosRenyi n) f (hV.basis 0) := by
      rw [hV.basis_zero]; rfl
    rw [h0eq] at hparseval
    linarith
  rw [hproj_var, ← hnorm_eq, Real.sqrt_sq (l2NormPMF_nonneg _ _)]
  simpa [erdosRenyi_eq_uniform, card_edge] using hlin

end RademacherAndLinearSymmetric

/-! ### Minimal Vertex Count, `fact:inclusion`, Semigroup Law, and Data Processing -/

section FactInclusionAndSemigroup

private theorem exists_choose_two_ge (d : ℕ) : ∃ v : ℕ, d + 1 ≤ v.choose 2 := by
  refine ⟨d + 2, ?_⟩
  rw [Nat.choose_two_right, show d + 2 - 1 = d + 1 by omega,
    Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  nlinarith

/-- Minimum number of vertices `d'` in any simple graph with `d + 1` edges
(`applications.tex:11, 27`). -/
noncomputable def minVerticesForEdges (d : ℕ) : ℕ :=
  Nat.find (exists_choose_two_ge d)

/-- `minVerticesForEdges d` satisfies `d + 1 ≤ (minVerticesForEdges d).choose 2`. -/
theorem choose_minVerticesForEdges_ge (d : ℕ) : d + 1 ≤ (minVerticesForEdges d).choose 2 := by
  unfold minVerticesForEdges
  exact Nat.find_spec (exists_choose_two_ge d)

/-- Minimality: `(minVerticesForEdges d - 1).choose 2 ≤ d`. -/
theorem choose_pred_minVerticesForEdges_le (d : ℕ) :
    (minVerticesForEdges d - 1).choose 2 ≤ d := by
  have hge2 : 2 ≤ minVerticesForEdges d := by
    by_contra hlt
    have hle1 : minVerticesForEdges d ≤ 1 := by omega
    have hch : (minVerticesForEdges d).choose 2 ≤ (1 : ℕ).choose 2 := Nat.choose_le_choose 2 hle1
    have hge := choose_minVerticesForEdges_ge d
    norm_num at hch
    omega
  have hlt := Nat.find_min (exists_choose_two_ge d)
    (show minVerticesForEdges d - 1 < Nat.find (exists_choose_two_ge d) by
      change minVerticesForEdges d - 1 < minVerticesForEdges d; omega)
  omega

/-- `minVerticesForEdges 0 = 2`. -/
theorem minVerticesForEdges_zero : minVerticesForEdges 0 = 2 := by
  have hge := choose_minVerticesForEdges_ge 0
  have hle : minVerticesForEdges 0 ≤ 2 := by
    unfold minVerticesForEdges
    exact Nat.find_min' (exists_choose_two_ge 0) (by decide : 0 + 1 ≤ (2 : ℕ).choose 2)
  have hge2 : 2 ≤ minVerticesForEdges 0 := by
    by_contra hlt
    have : (minVerticesForEdges 0).choose 2 ≤ (1 : ℕ).choose 2 := Nat.choose_le_choose 2 (by omega)
    norm_num at this; omega
  omega

/-- `minVerticesForEdges 1 = 3`. -/
theorem minVerticesForEdges_one : minVerticesForEdges 1 = 3 := by
  have hge := choose_minVerticesForEdges_ge 1
  have hle : minVerticesForEdges 1 ≤ 3 := by
    unfold minVerticesForEdges
    exact Nat.find_min' (exists_choose_two_ge 1) (by decide : 1 + 1 ≤ (3 : ℕ).choose 2)
  have hge3 : 3 ≤ minVerticesForEdges 1 := by
    by_contra hlt
    have : (minVerticesForEdges 1).choose 2 ≤ (2 : ℕ).choose 2 := Nat.choose_le_choose 2 (by omega)
    norm_num at this; omega
  omega

/-- Sharp lower bound `√(2 d) < minVerticesForEdges d` for all `d ≥ 1`
(in particular `√d < minVerticesForEdges d / √2` and `√d ≤ minVerticesForEdges d` for all `d`). -/
theorem sqrt_two_mul_lt_minVerticesForEdges {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt (2 * (d : ℝ)) < (minVerticesForEdges d : ℝ) := by
  have hge := choose_minVerticesForEdges_ge d
  have hsq : 2 * d < minVerticesForEdges d * minVerticesForEdges d := by
    rw [Nat.choose_two_right] at hge
    have h1 : 2 * (d + 1) ≤ minVerticesForEdges d * (minVerticesForEdges d - 1) := by omega
    have h2 : minVerticesForEdges d * (minVerticesForEdges d - 1) ≤
        minVerticesForEdges d * minVerticesForEdges d :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    omega
  have hpos : 0 < minVerticesForEdges d := by nlinarith
  refine Real.sqrt_lt' (Nat.cast_pos.mpr hpos) |>.mpr ?_
  rw [sq]
  exact_mod_cast hsq

/-- Elementary lower bound `√d ≤ minVerticesForEdges d` for all `d : ℕ` (`applications.tex:11`). -/
theorem sqrt_le_minVerticesForEdges (d : ℕ) :
    Real.sqrt (d : ℝ) ≤ (minVerticesForEdges d : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [minVerticesForEdges_zero]
  · calc Real.sqrt (d : ℝ) ≤ Real.sqrt (2 * (d : ℝ)) :=
          Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) d])
      _ ≤ (minVerticesForEdges d : ℝ) := (sqrt_two_mul_lt_minVerticesForEdges hd).le

/-- **Fact `fact:inclusion`** (`applications.tex:26-28`): for any $0 < p < 1$ and $d \in \mathbb{N}$
the top eigenspace $\lambda_{|\cdot| > p^{d'}}(T^{\mathrm{sym}}_p)$ (equivalently
$\lambda_{> p^{d'}}(T^{\mathrm{sym}}_p)$) is contained in $\mathcal{F}_{\le d}$, where
$d' = \mathrm{minVerticesForEdges}\ d$. -/
theorem fact_inclusion (n d : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    eigenspaceAbsGt (permutedVertexResample n p hp0.le hp1.le) (p ^ minVerticesForEdges d) ≤
      lowDegreeGraphs n d := by
  have hge2 : 2 ≤ minVerticesForEdges d := by
    by_contra hlt
    have hch : (minVerticesForEdges d).choose 2 ≤ (1 : ℕ).choose 2 :=
      Nat.choose_le_choose 2 (by omega)
    have hge := choose_minVerticesForEdges_ge d
    norm_num at hch; omega
  have h1 := fact_inclusion_permutedVertexResample n (minVerticesForEdges d - 1) hp0 hp1
    (show p ^ (minVerticesForEdges d - 1 + 1) ≤ p ^ minVerticesForEdges d by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ minVerticesForEdges d)])
  have hmono : lowDegreeGraphs n ((minVerticesForEdges d - 1).choose 2) ≤ lowDegreeGraphs n d :=
    Submodule.span_mono (Set.image_mono fun S (hS : S.card ≤ (minVerticesForEdges d - 1).choose 2) ↦
      hS.trans (choose_pred_minVerticesForEdges_le d))
  exact h1.trans hmono

/-- Semigroup law for `permutedVertexResample`:
$M^{\mathrm{sym}}_{p_1} \cdot M^{\mathrm{sym}}_{p_2} = M^{\mathrm{sym}}_{p_1 p_2}$. -/
theorem permutedVertexResample_mul (n : ℕ) {p₁ p₂ : ℝ} (h10 : 0 ≤ p₁) (h11 : p₁ ≤ 1)
    (h20 : 0 ≤ p₂) (h21 : p₂ ≤ 1) :
    permutedVertexResample n p₁ h10 h11 * permutedVertexResample n p₂ h20 h21 =
      permutedVertexResample n (p₁ * p₂) (mul_nonneg h10 h20)
        ((mul_le_of_le_one_left h20 h11).trans h21) := by
  have hstep (G : GraphBits n) :
      (permutedVertexResample n p₁ h10 h11 * permutedVertexResample n p₂ h20 h21).step G =
        (permutedVertexResample n (p₁ * p₂) (mul_nonneg h10 h20)
          ((mul_le_of_le_one_left h20 h11).trans h21)).step G := by
    refine pmf_eq_of_expect_graphChi fun S ↦ ?_
    have hexp (M : MarkovChain (GraphBits n)) :
        expectPMF (M.step G) (graphChi n S) = noiseOp M (graphChi n S) G := by
      rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, expectPMF_eq_sum]
    rw [hexp, hexp]
    have hnoop : noiseOp (permutedVertexResample n p₁ h10 h11 * permutedVertexResample n p₂ h20 h21)
          (graphChi n S) =
        noiseOp (permutedVertexResample n (p₁ * p₂) (mul_nonneg h10 h20)
          ((mul_le_of_le_one_left h20 h11).trans h21)) (graphChi n S) := by
      rw [noiseOp_mul, permutedVertexResample_eq_mul, permutedVertexResample_eq_mul,
        permutedVertexResample_eq_mul,
        noiseOp_mul, noiseOp_mul, noiseOp_mul]
      rw [← noiseOp_permuteChain_comm_vertexResample n h10 h11, noiseOp_permuteChain_idemp]
      congr 1
      rw [noiseOp_vertexResample_graphChi, map_smul, noiseOp_vertexResample_graphChi,
        noiseOp_vertexResample_graphChi, smul_smul, mul_pow, mul_comm (p₁ ^ _)]
    rw [hnoop]
  cases M₁ : permutedVertexResample n p₁ h10 h11 with
  | mk s₁ =>
    cases M₂ : permutedVertexResample n p₂ h20 h21 with
    | mk s₂ =>
      cases M₃ : permutedVertexResample n (p₁ * p₂) (mul_nonneg h10 h20)
          ((mul_le_of_le_one_left h20 h11).trans h21) with
      | mk s₃ =>
        have hfun : (MarkovChain.mk s₁ * MarkovChain.mk s₂).step = (MarkovChain.mk s₃).step :=
          funext fun G ↦ by simpa [M₁, M₂, M₃] using hstep G
        cases hfun
        rfl

/-- Data processing inequality for `relDensityLInf` under any Markov kernel `M`:
$\|d(M(P'))/d(M(P))\|_\infty \le \|dP'/dP\|_\infty$ whenever `P'.support ⊆ P.support`. -/
theorem relDensityLInf_markovPushforward_le {Ω : Type*} [Finite Ω] (M : MarkovChain Ω)
    {P' P : PMF Ω} (hsupp : P'.support ⊆ P.support) :
    relDensityLInf (markovPushforward M P') (markovPushforward M P) ≤ relDensityLInf P' P := by
  have := Fintype.ofFinite Ω
  refine relDensityLInf_le_of_forall (lInfNorm_nonneg _) fun y ↦ ?_
  rw [markovPushforward_eq_bind, markovPushforward_eq_bind, Cslib.Probability.PMF.bind_apply_toReal,
    Cslib.Probability.PMF.bind_apply_toReal, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  by_cases hP0 : P x = 0
  · have hP'0 : P' x = 0 := by
      by_contra hne
      exact (PMF.mem_support_iff P x).mp (hsupp ((PMF.mem_support_iff P' x).mpr hne)) hP0
    simp [hP0, hP'0]
  · have hPpos : 0 < (P x).toReal := ENNReal.toReal_pos hP0 (P.apply_ne_top x)
    have hrat := abs_le_lInfNorm (relDensity P' P) x
    rw [relDensity_eq_div, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hPpos.le)] at hrat
    have hpt : (P' x).toReal ≤ relDensityLInf P' P * (P x).toReal := (div_le_iff₀ hPpos).mp hrat
    calc (P' x).toReal * (M.step x y).toReal
        ≤ (relDensityLInf P' P * (P x).toReal) * (M.step x y).toReal :=
          mul_le_mul_of_nonneg_right hpt ENNReal.toReal_nonneg
      _ = relDensityLInf P' P * ((P x).toReal * (M.step x y).toReal) := by ring

/-- Low-degree advantage contraction under `permutedVertexResample`:
`familyAdv (markovPushforward (permutedVertexResample n p) P') (erdosRenyi n) (lowDegreeGraphs n d)`
is at most `familyAdv P' (erdosRenyi n) (lowDegreeGraphs n d)` (`applications.tex:93`). -/
theorem familyAdv_markovPushforward_permutedVertexResample_le (n d : ℕ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P' : PMF (GraphBits n)) :
    familyAdv (markovPushforward (permutedVertexResample n p hp0 hp1) P') (erdosRenyi n)
        (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) ≤
      familyAdv P' (erdosRenyi n) (lowDegreeGraphs n d : Set (GraphBits n → ℝ)) := by
  let M := permutedVertexResample n p hp0 hp1
  have hsupp₂ : P'.support ⊆ (erdosRenyi n).support := fun _ _ ↦ by simp [erdosRenyi_eq_uniform]
  have hrev := permutedVertexResample_isReversible n hp0 hp1
  have hne : (testAdv (markovPushforward M P') (erdosRenyi n) ''
      (lowDegreeGraphs n d : Set (GraphBits n → ℝ))).Nonempty :=
    ⟨testAdv (markovPushforward M P') (erdosRenyi n) 0, 0, (lowDegreeGraphs n d).zero_mem, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨f, hf, rfl⟩
  -- Check `noiseOp M f ∈ lowDegreeGraphs n d` and `‖noiseOp M f‖_2 ≤ ‖f‖_2`.
  have hTf_mem : noiseOp M f ∈ lowDegreeGraphs n d := by
    rw [lowDegreeGraphs] at hf ⊢
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨S, hS, rfl⟩ := hg
      have hP : noiseOp (permuteChain n) (graphChi n S) =
          ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) •
            ∑ π : Equiv.Perm (Fin n), graphChi n (S.map (permuteEdgeEquiv π⁻¹).toEmbedding) := by
        funext G
        rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, ← expectPMF_eq_sum]
        change expectPMF
            ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun π ↦ permuteGraph π G))
            (graphChi n S) = _
        rw [expectPMF_map, expectPMF_eq_sum]
        simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← mul_sum]
        congr 1; refine sum_congr rfl fun π _ ↦ ?_
        exact graphChi_permuteGraph π S G
      dsimp only [M]
      rw [permutedVertexResample_eq_mul, noiseOp_mul, noiseOp_vertexResample_graphChi, map_smul, hP]
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun π _ ↦ ?_))
      exact Submodule.subset_span ⟨S.map (permuteEdgeEquiv π⁻¹).toEmbedding, by simpa using hS, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add g₁ g₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul a g _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih
  have hnoise (g : GraphBits n → ℝ) (G : GraphBits n) : noiseOp M g G = expectPMF (M.step G) g := by
    rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, ← expectPMF_eq_sum]
  have hnorm_le : l2NormPMF (erdosRenyi n) (noiseOp M f) ≤ l2NormPMF (erdosRenyi n) f := by
    have hpt (G : GraphBits n) : noiseOp M f G ^ 2 ≤ noiseOp M (fun H ↦ f H ^ 2) G := by
      rw [hnoise, hnoise]
      have hsq := l1NormPMF_le_l2NormPMF (M.step G) f
      have habs : |expectPMF (M.step G) f| ≤ l2NormPMF (M.step G) f :=
        (abs_expectPMF_le _ _).trans hsq
      rw [← sq_abs (expectPMF (M.step G) f), ← l2NormPMF_sq]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hstat : expectPMF (erdosRenyi n) (noiseOp M (fun H ↦ f H ^ 2)) =
        expectPMF (erdosRenyi n) (fun H ↦ f H ^ 2) := by
      have hsym := hrev.sum_mul_stepOp_comm (fun _ ↦ (1 : ℝ)) (fun H ↦ f H ^ 2)
      have h1 : noiseOp M (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
        funext G; rw [hnoise, expectPMF_const]
      simpa [expectPMF_eq_sum, noiseOp_eq_stepOp, h1] using hsym
    rw [l2NormPMF_eq_sqrt, l2NormPMF_eq_sqrt]
    exact Real.sqrt_le_sqrt ((expectPMF_mono (erdosRenyi n) hpt).trans_eq hstat)
  have hE_P : expectPMF (markovPushforward M P') f = expectPMF P' (noiseOp M f) := by
    rw [markovPushforward_eq_bind, expectPMF_bind]
    refine sum_congr rfl fun G _ ↦ ?_
    rw [hnoise]
  have hE_N : expectPMF (erdosRenyi n) f = expectPMF (erdosRenyi n) (noiseOp M f) := by
    have hsym := hrev.sum_mul_stepOp_comm (fun _ ↦ (1 : ℝ)) f
    have h1 : noiseOp M (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
      funext G; rw [noiseOp_eq_stepOp, MarkovChain.stepOp_apply, ← expectPMF_eq_sum,
        expectPMF_const]
    simpa [expectPMF_eq_sum, noiseOp_eq_stepOp, h1] using hsym.symm
  by_cases h0 : l2NormPMF (erdosRenyi n) (noiseOp M f) = 0
  · have hTf0 : ∀ G, noiseOp M f G = 0 := by
      intro G
      have hle : ((erdosRenyi n) G).toReal * noiseOp M f G ^ 2 ≤
          expectPMF (erdosRenyi n) (fun H ↦ noiseOp M f H ^ 2) :=
        single_le_sum (fun H _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) (mem_univ G)
      rw [← l2NormPMF_sq, h0, zero_pow two_ne_zero] at hle
      have hpos : 0 < ((erdosRenyi n) G).toReal := by simp [erdosRenyi_eq_uniform]
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (noiseOp M f G)])
    have hdiff0 : expectPMF (markovPushforward M P') f - expectPMF (erdosRenyi n) f = 0 := by
      rw [hE_P, hE_N, expectPMF_eq_sum, expectPMF_eq_sum]
      have h1 : ∑ G : GraphBits n, (P' G).toReal * noiseOp M f G = 0 :=
        sum_eq_zero fun G _ ↦ by rw [hTf0 G, mul_zero]
      have h2 : ∑ G : GraphBits n, ((erdosRenyi n) G).toReal * noiseOp M f G = 0 :=
        sum_eq_zero fun G _ ↦ by rw [hTf0 G, mul_zero]
      rw [h1, h2, sub_self]
    rw [testAdv_eq_div, hdiff0, zero_div]
    have ht0 : testAdv P' (erdosRenyi n) 0 = 0 := by simp [testAdv_eq_div]
    exact ht0 ▸ le_csSup (bddAbove_testAdv_of_support_subset hsupp₂ _)
      ⟨0, (lowDegreeGraphs n d).zero_mem, rfl⟩
  · have hTf_pos : 0 < l2NormPMF (erdosRenyi n) (noiseOp M f) :=
      lt_of_le_of_ne (l2NormPMF_nonneg _ _) (Ne.symm h0)
    have hf_pos : 0 < l2NormPMF (erdosRenyi n) f := lt_of_lt_of_le hTf_pos hnorm_le
    rcases le_or_gt (expectPMF P' (noiseOp M f) - expectPMF (erdosRenyi n) (noiseOp M f)) 0 with
      hneg | hpos
    · have hle0 : testAdv (markovPushforward M P') (erdosRenyi n) f ≤ 0 := by
        rw [testAdv_eq_div, hE_P, hE_N]; exact div_nonpos_of_nonpos_of_nonneg hneg hf_pos.le
      have ht0 : testAdv P' (erdosRenyi n) 0 = 0 := by simp [testAdv_eq_div]
      exact hle0.trans (ht0 ▸ le_csSup (bddAbove_testAdv_of_support_subset hsupp₂ _)
        ⟨0, (lowDegreeGraphs n d).zero_mem, rfl⟩)
    · have hdiv : testAdv (markovPushforward M P') (erdosRenyi n) f ≤
          testAdv P' (erdosRenyi n) (noiseOp M f) := by
        rw [testAdv_eq_div, testAdv_eq_div, hE_P, hE_N]
        exact div_le_div_of_nonneg_left hpos.le hTf_pos hnorm_le
      exact hdiv.trans (le_csSup (bddAbove_testAdv_of_support_subset hsupp₂ _)
        ⟨noiseOp M f, hTf_mem, rfl⟩)

end FactInclusionAndSemigroup

end Papers.arxiv_2505_01990
