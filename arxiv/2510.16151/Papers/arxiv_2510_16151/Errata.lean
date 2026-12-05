module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Cristina Dalfó, Miquel Àngel
   Fiol, "The Shannon Capacity of Graph Powers", arXiv:2510.16151,
   https://arxiv.org/abs/2510.16151, DOI: https://doi.org/10.1109/tit.2025.3628011. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2510_16151.CoxeterBounds
public import Papers.arxiv_2510_16151.Defs
public import Papers.arxiv_2510_16151.Examples
public import Papers.arxiv_2510_16151.HaemersRank
public import Papers.arxiv_2510_16151.LovaszTheta
public import Papers.arxiv_2510_16151.RatioBound

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Explicit Counterexamples and Disproofs for Source Discrepancies

Case-1 disproof theorems (under strictly standard Lean axioms) refuting the literal unamended
claims, formulas, and captions in Abiad–Dalfó–Fiol (`arXiv:2510.16151`):

1. `erratum_coro_Sha_Hoff_two_k3` (`main.tex:465-469`): `K_3 = cycleGraph 3` satisfies all literal
   hypotheses of Corollary `coro:Sha-Hoff`(ii), yet `θ_{i-1} = θ_0 = δ = 2` makes the denominator
   vanish and gives `ratioBoundTwo = 0 < 1 = Θ(K_3^2)` (repaired by `3 ≤ numDistinctEigenvalues G`).
2. `erratum_coro_Sha_Hoff_three_and_coxeter` (`main.tex:471, 535`): the Coxeter threshold typo
   `-(δ - θ_4)/(θ_4 + 1)` equals `2√2 + 1 ≠ √2 - 1`, and on `(cycleGraph 7)ᶜ` the printed
   threshold `-(δ^2 + δ θ_d - n_t)/(δ(θ_d + 1))` (missing the factor `2` on `n_t`) strictly
   exceeds every non-principal eigenvalue `θ_s`.
3. `erratum_lovasz_primal_spectralRadius` (`main.tex:602-606, 633-636`): minimizing spectral
   radius `ρ(A)` over `LovaszPrimalSet` strictly exceeds `ϑ(G)` on `pendantK5Graph` (`K_5` plus
   a pendant vertex, `ϑ = 2 < √5 ≤ ρ(A)`), and the proof matrix `A_2` on `C_6` has spectral
   radius `≥ 4 ≠ 2 = tr(f_2(A))` (while `λ_max` works).
4. `erratum_lovaszTheta_even_cycle` (`main.tex:663`): `ϑ(C_6) = 3 ≠ 2`.
5. `erratum_shannonPoly_supportCard` (`main.tex:813`): on `C_5`, every feasible `1`-Shannon
   polynomial has `|{i | s(θ_i) ≠ 0}| = 2 < √5 = Θ(C_5)`, and `rank(s_1(A)) = 3 ≠ 2`.
6. `erratum_srg_tau_and_minRank` (`main.tex:831, 837`): on `K_{3,3}`, the printed formula for `τ`
   returns `0 ≠ -3`, and `min(1 + m(θ), 1 + m(τ)) = 2 < 3 ≤ R_ℝ(K_{3,3})`.
7. `erratum_coxeter_table2_k1` (`main.tex:547`): in Table 2 row `k = 1`, `tr f_1 = 4 + 6√2`
   strictly exceeds `12.4852` (truncated, `4 + 6√2 ≠ 12.4852`), and `α_1(C) = 12 < 4 + 6√2`,
   so equality `Θ(C) = 12.4852` is unproved.
8. `erratum_shannonPoly_schlafli_and_mclaughlin` (`main.tex:819, 824`): on the McLaughlin first
   subconstituent (`G_M`), `s_M(x) = (x - 2)/28` fails `\eqref{MILP-Shannon-poly}` with weighted
   sum `-8 ≠ 1` and diagonal `-2/28 ≠ 1/112` (true normalized `s_1(x) = -(x - 2)/224`); on the
   Schläfli complement (`G_S`), `(1 - x)/20` has weighted sum `27/20 ≠ 1` and diagonal
   `1/20 ≠ 1/27` (true normalized `s_1(x) = (1 - x)/27`).
-/

public section

open scoped Finset Matrix Polynomial InnerProductSpace
open SimpleGraph (cycleGraph)

namespace Papers.arxiv_2510_16151

/-! ### 1. Corollary `coro:Sha-Hoff`(ii) Missing `3 ≤ numDistinctEigenvalues G` -/

section ErratumRatioBoundTwo

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

/-- **Erratum 1 (`main.tex:465-469`)**: `K_3 = cycleGraph 3` is connected and `2`-regular (`δ ≥ 2`)
with largest eigenvalue `≤ -1` at `i = 1` (`θ_1 = -1`), yet `θ_{i-1} = θ_0 = 2 = δ`, so the literal
denominator vanishes and `ratioBoundTwo = 0 < 1 = Θ(K_3^2)`. -/
theorem erratum_coro_Sha_Hoff_two_k3 :
    let G := cycleGraph 3
    G.Connected ∧ G.IsRegularOfDegree 2 ∧ 2 ≤ 2 ∧
      numDistinctEigenvalues G = 2 ∧
      ∃ hlt : 1 < numDistinctEigenvalues G,
        let i : Fin (numDistinctEigenvalues G) := ⟨1, hlt⟩
        distinctEigenvalues G i = -1 ∧
          (∀ j : Fin (numDistinctEigenvalues G), distinctEigenvalues G j ≤ -1 → i ≤ j) ∧
          distinctEigenvalues G ⟨i.val - 1, Nat.sub_lt_of_lt i.isLt⟩ = 2 ∧
          ((2 : ℝ) - distinctEigenvalues G i) *
            ((2 : ℝ) - distinctEigenvalues G ⟨i.val - 1, Nat.sub_lt_of_lt i.isLt⟩) = 0 ∧
          (G.graphPower 2).shannonCapacity = 1 ∧
          ratioBoundTwo 3 2 (distinctEigenvalues G i)
            (distinctEigenvalues G ⟨i.val - 1, Nat.sub_lt_of_lt i.isLt⟩) = 0 ∧
          ¬ ((G.graphPower 2).shannonCapacity ≤
            ratioBoundTwo 3 2 (distinctEigenvalues G i)
              (distinctEigenvalues G ⟨i.val - 1, Nat.sub_lt_of_lt i.isLt⟩)) := by
  intro G
  have htop : G = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;> decide
  have hconn : G.Connected := htop ▸ SimpleGraph.connected_top
  have _ : Nonempty (Fin 3) := hconn.nonempty
  have hreg : G.IsRegularOfDegree 2 := SimpleGraph.isRegularOfDegree_cycleGraph (by omega)
  have hset : distinctEigenvalueFinset G = {-1, 2} := by
    ext θ
    rw [distinctEigenvalueFinset_def, Multiset.mem_toFinset,
      SimpleGraph.mem_roots_charpoly_cycleGraph_iff (by omega : 3 ≤ 3)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · right; simp
      · left; simp [cos_two_pi_div_three]; ring
    · rintro (rfl | rfl)
      · exact ⟨1, by omega, by simp [cos_two_pi_div_three]; ring⟩
      · exact ⟨0, by omega, by simp⟩
  have hnum : numDistinctEigenvalues G = 2 := by
    rw [numDistinctEigenvalues_def, hset, Finset.card_pair (by norm_num)]
  have hlt : 1 < numDistinctEigenvalues G := by omega
  let i : Fin (numDistinctEigenvalues G) := ⟨1, hlt⟩
  have h0 : distinctEigenvalues G ⟨0, by omega⟩ = 2 := by
    simpa using distinctEigenvalues_zero_eq_degree hreg
  have h1 : distinctEigenvalues G i = -1 := by
    have hm := distinctEigenvalues_mem G i
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact h
    · exfalso
      have hlt_eig : distinctEigenvalues G i < distinctEigenvalues G ⟨0, by omega⟩ :=
        distinctEigenvalues_strictAnti G (by change (0 : ℕ) < 1; omega)
      linarith
  have hmin : ∀ j : Fin (numDistinctEigenvalues G), distinctEigenvalues G j ≤ -1 → i ≤ j := by
    intro j hj
    rcases (by omega : j.val = 0 ∨ j.val = 1) with hj0 | hj1
    · exfalso
      rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, h0] at hj
      linarith
    · exact Nat.le_of_eq hj1.symm
  have hpow : (G.graphPower 2).shannonCapacity = 1 := by
    rw [htop, SimpleGraph.graphPower_top (by omega), SimpleGraph.shannonCapacity_top]
  have hrb : ratioBoundTwo 3 2 (distinctEigenvalues G i)
      (distinctEigenvalues G ⟨i.val - 1, Nat.sub_lt_of_lt i.isLt⟩) = 0 := by
    rw [show (⟨i.val - 1, Nat.sub_lt_of_lt i.isLt⟩ : Fin (numDistinctEigenvalues G)) =
        ⟨0, by omega⟩ from Fin.ext rfl, h0, h1, ratioBoundTwo_def]
    norm_num
  refine ⟨hconn, hreg, le_rfl, hnum, hlt, h1, hmin, h0, ?_, hpow, hrb, ?_⟩
  · rw [show (⟨i.val - 1, Nat.sub_lt_of_lt i.isLt⟩ : Fin (numDistinctEigenvalues G)) =
        ⟨0, by omega⟩ from Fin.ext rfl, h0, h1]
    norm_num
  · rw [hpow, hrb]; norm_num

end ErratumRatioBoundTwo

/-! ### 2. Corollary `coro:Sha-Hoff`(iii) Triangle Threshold and Coxeter Typo -/

section ErratumKaviNewmanThreshold

private def cycleSevenComplShift (c : Fin 7) : (cycleGraph 7)ᶜ ≃g (cycleGraph 7)ᶜ where
  toEquiv :=
    { toFun := (· + c)
      invFun := (· - c)
      left_inv := fun _ ↦ add_sub_cancel_right _ _
      right_inv := fun _ ↦ sub_add_cancel _ _ }
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, SimpleGraph.compl_adj, ne_eq, add_left_inj,
      SimpleGraph.cycleGraph_adj']
    have h1 : u + c - (v + c) = u - v := by abel
    have h2 : v + c - (u + c) = v - u := by abel
    rw [h1, h2]

private lemma adjMatrix_cast_int_pow (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] (m : ℕ) :
    ((G.adjMatrix ℤ) ^ m).map Int.cast = (G.adjMatrix ℝ) ^ m := by
  induction m with
  | zero =>
    ext u v
    by_cases huv : u = v <;> simp [huv]
  | succ m ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext u v
    simp only [Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp

private lemma adjMatrix_cycleSevenCompl_cubic_poly :
    ∀ u v : Fin 7,
      let A : Matrix (Fin 7) (Fin 7) ℤ := (cycleGraph 7)ᶜ.adjMatrix ℤ
      ((A ^ 3 : Matrix (Fin 7) (Fin 7) ℤ) u v) +
        2 * ((A ^ 2 : Matrix (Fin 7) (Fin 7) ℤ) u v) - A u v -
        (if u = v then 1 else 0) = 13 := by
  decide

private lemma adjMatrix_cycleSevenCompl_cube_diag :
    ∀ v : Fin 7, (((cycleGraph 7)ᶜ.adjMatrix ℤ) ^ 3) v v = 6 := by
  decide

private lemma cycleSevenCompl_cubic_mulVec_eq {v : Fin 7 → ℝ}
    (h1 : (1 : Fin 7 → ℝ) ⬝ᵥ v = 0) :
    (((cycleGraph 7)ᶜ.adjMatrix ℝ) ^ 3 + 2 • ((cycleGraph 7)ᶜ.adjMatrix ℝ) ^ 2 -
      (cycleGraph 7)ᶜ.adjMatrix ℝ - 1) *ᵥ v = 0 := by
  have hreal : ((cycleGraph 7)ᶜ.adjMatrix ℝ) ^ 3 + 2 • ((cycleGraph 7)ᶜ.adjMatrix ℝ) ^ 2 -
      (cycleGraph 7)ᶜ.adjMatrix ℝ - 1 = 13 • Matrix.of (fun _ _ : Fin 7 ↦ (1 : ℝ)) := by
    ext u w
    have hint := adjMatrix_cycleSevenCompl_cubic_poly u w
    dsimp only at hint
    have hintR : ((((cycleGraph 7)ᶜ.adjMatrix ℤ ^ 3 : Matrix (Fin 7) (Fin 7) ℤ) u w : ℝ)) +
        2 * (((cycleGraph 7)ᶜ.adjMatrix ℤ ^ 2 : Matrix (Fin 7) (Fin 7) ℤ) u w : ℝ) -
        (((cycleGraph 7)ᶜ.adjMatrix ℤ) u w : ℝ) - (if u = w then (1 : ℝ) else 0) = 13 := by
      exact_mod_cast hint
    have h3 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℝ ↦ M u w)
      (adjMatrix_cast_int_pow (cycleGraph 7)ᶜ 3)
    have h2 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℝ ↦ M u w)
      (adjMatrix_cast_int_pow (cycleGraph 7)ᶜ 2)
    have h1m : ((cycleGraph 7)ᶜ.adjMatrix ℝ) u w =
        (((cycleGraph 7)ᶜ.adjMatrix ℤ) u w : ℝ) := by
      simp only [SimpleGraph.adjMatrix_apply]
      split_ifs <;> simp
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [← h3, ← h2, h1m, Matrix.map_apply, Matrix.map_apply]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    by_cases huw : u = w <;> simp only [huw, ↓reduceIte] at hintR ⊢ <;> linarith
  have hsum : (∑ j : Fin 7, v j) = 0 := by
    simpa [dotProduct] using h1
  rw [hreal, Matrix.smul_mulVec]
  ext u
  simp [Matrix.mulVec, dotProduct, hsum]

private lemma cycleSevenCompl_adjMatrix_eq :
    (cycleGraph 7)ᶜ.adjMatrix ℝ =
      Matrix.of (fun _ _ : Fin 7 ↦ (1 : ℝ)) - 1 - (cycleGraph 7).adjMatrix ℝ := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [SimpleGraph.adjMatrix_apply]
  · by_cases hadj : (cycleGraph 7).Adj u v <;>
      simp [SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj, Matrix.one_apply_ne huv, huv, hadj]

private lemma root_in_Ioo_of_poly_sign_change (p : ℝ[X]) {a b : ℝ} (hab : a < b)
    (ha : p.eval a < 0) (hb : 0 < p.eval b) :
    ∃ r ∈ Set.Ioo a b, p.eval r = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (p.eval a) (p.eval b) := ⟨ha.le, hb.le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hab.le p.continuous.continuousOn h0
  refine ⟨r, ⟨lt_of_le_of_ne hr_mem.1 ?_, lt_of_le_of_ne hr_mem.2 ?_⟩, hr_eq⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

private lemma root_in_Ioo_of_poly_sign_change' (p : ℝ[X]) {a b : ℝ} (hab : a < b)
    (ha : 0 < p.eval a) (hb : p.eval b < 0) :
    ∃ r ∈ Set.Ioo a b, p.eval r = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (p.eval b) (p.eval a) := ⟨hb.le, ha.le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hab.le p.continuous.continuousOn h0
  refine ⟨r, ⟨lt_of_le_of_ne hr_mem.1 ?_, lt_of_le_of_ne hr_mem.2 ?_⟩, hr_eq⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

/-- **Erratum 2 (`main.tex:471, 535`)**:
1. In Example `ex:coxeter2`, the printed threshold `-(δ - θ_4)/(θ_4 + 1)` equals `2√2 + 1`,
   whereas `kaviNewmanThreshold coxeterGraph 3 0 = √2 - 1`.
2. On `(cycleGraph 7)ᶜ` (`n = 7`, `δ = 4 ≥ 3`, `3`-partially walk-regular, `n_t = 3` triangles
   per vertex), the printed threshold `-(δ^2 + δ θ_d - n_t) / (δ (θ_d + 1))` (with `n_t` instead of
   `2 n_t`) exceeds `θ_1`, so NO non-principal eigenvalue satisfies `printedT ≤ θ_s`, while the
   repaired `kaviNewmanThreshold` (`2 n_t`) satisfies `kaviNewmanThreshold < θ_1`. -/
theorem erratum_coro_Sha_Hoff_three_and_coxeter :
    (-((3 : ℝ) - (-1 - Real.sqrt 2)) / ((-1 - Real.sqrt 2) + 1) = 2 * Real.sqrt 2 + 1 ∧
      2 * Real.sqrt 2 + 1 ≠ kaviNewmanThreshold coxeterGraph 3 0 ∧
      kaviNewmanThreshold coxeterGraph 3 0 = Real.sqrt 2 - 1) ∧
    (let G := (cycleGraph 7)ᶜ
    G.Connected ∧ G.IsRegularOfDegree 4 ∧ G.IsPartiallyWalkRegular 3 ∧
      (∀ v : Fin 7, (G.trianglesAt v).card = 3) ∧
      numDistinctEigenvalues G = 4 ∧
      ∃ h1 : 1 < numDistinctEigenvalues G, ∃ h3 : 3 < numDistinctEigenvalues G,
        let θ₁ := distinctEigenvalues G ⟨1, h1⟩
        let θ₃ := distinctEigenvalues G ⟨3, h3⟩
        let printedT := -((4 : ℝ) ^ 2 + 4 * θ₃ - 3) / (4 * (θ₃ + 1))
        θ₁ < printedT ∧
          (∀ j : Fin (numDistinctEigenvalues G), 0 < j.val →
            ¬ printedT ≤ distinctEigenvalues G j) ∧
          kaviNewmanThreshold G 4 3 < θ₁) := by
  refine ⟨?_, ?_⟩
  · have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
    have hden : (-1 - Real.sqrt 2 : ℝ) + 1 ≠ 0 := by linarith
    have hval : -((3 : ℝ) - (-1 - Real.sqrt 2)) / ((-1 - Real.sqrt 2) + 1) =
        2 * Real.sqrt 2 + 1 := by
      rw [div_eq_iff hden]
      linear_combination 2 * hsq
    have _ : Nonempty (Fin 7 × Fin 4) := coxeterGraph_connected.nonempty
    have hk := coxeterGraph_kaviNewmanThreshold
    refine ⟨hval, ?_, hk⟩
    rw [hk]
    linarith
  · intro G
    have hconn : G.Connected := by
      have h0 : ∀ v : Fin 7, G.Reachable 0 v := fun v ↦ by
        have hreach : ∀ w : Fin 7, w = 0 ∨ G.Adj 0 w ∨ ∃ x : Fin 7, G.Adj 0 x ∧ G.Adj x w := by
          decide
        rcases hreach v with rfl | h0v | ⟨x, h0x, hxv⟩
        · exact SimpleGraph.Reachable.refl 0
        · exact h0v.reachable
        · exact h0x.reachable.trans hxv.reachable
      exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
    have _ : Nonempty (Fin 7) := hconn.nonempty
    have hreg : G.IsRegularOfDegree 4 := fun v ↦ by
      rw [← G.card_neighborFinset_eq_degree]
      fin_cases v <;> decide
    have hpwr : G.IsPartiallyWalkRegular 3 :=
      SimpleGraph.isPartiallyWalkRegular_of_forall_exists_iso G
        (fun u v ↦ ⟨cycleSevenComplShift (v - u), by simp [cycleSevenComplShift]⟩) 3
    have htri : ∀ v : Fin 7, (G.trianglesAt v).card = 3 := fun v ↦ by
      have hc := G.adjMatrix_cube_apply_self (R := ℝ) v
      have h6 : ((G.adjMatrix ℝ) ^ 3) v v = 6 := by
        have h3 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℝ ↦ M v v)
          (adjMatrix_cast_int_pow G 3)
        rw [← h3, Matrix.map_apply, adjMatrix_cycleSevenCompl_cube_diag v]
        norm_num
      rw [h6] at hc
      have hcN : 2 * (G.trianglesAt v).card = 6 := by exact_mod_cast hc.symm
      omega
    let P : ℝ[X] := Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 - Polynomial.X - 1
    have hP_deg : P.natDegree = 3 := by
      have hd3 : (Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 - Polynomial.X - (1 : ℝ[X])).natDegree
          = 3 := by
        compute_degree!
      exact hd3
    have hP_ne0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hP_deg
    let lam : ℕ → ℝ := fun j ↦ -1 - 2 * Real.cos (2 * Real.pi * (j : ℝ) / 7)
    have hcos_eig : ∀ j ∈ ({1, 2, 3} : Finset ℕ),
        G.adjMatrix ℝ *ᵥ SimpleGraph.cycleCosVec 7 j = lam j • SimpleGraph.cycleCosVec 7 j := by
      intro j hj
      have hj_le : 2 * j ≤ 7 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> omega
      have hj0 : 0 ≠ j := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> omega
      have hsum : (∑ u : Fin 7, SimpleGraph.cycleCosVec 7 j u) = 0 := by
        have hd := SimpleGraph.dotProduct_cycleCosVec (n := 7) (by omega) (j := 0) (k := j)
          (by omega) hj_le
        rw [dotProduct] at hd
        simp only [SimpleGraph.cycleCosVec_zero, one_mul, hj0, ↓reduceIte] at hd
        exact hd
      have hJ : Matrix.of (fun _ _ : Fin 7 ↦ (1 : ℝ)) *ᵥ SimpleGraph.cycleCosVec 7 j = 0 := by
        ext u
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, Pi.zero_apply, hsum]
      rw [cycleSevenCompl_adjMatrix_eq, Matrix.sub_mulVec, Matrix.sub_mulVec, hJ, Matrix.one_mulVec,
        SimpleGraph.adjMatrix_mulVec_cycleCosVec (n := 7) (by omega) j, zero_sub]
      ext u
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, lam]
      ring
    have hcos_ne0 : ∀ j : ℕ, SimpleGraph.cycleCosVec 7 j ≠ 0 := fun j h0 ↦ by
      have hval := congrFun h0 ⟨0, by omega⟩
      simp [SimpleGraph.cycleCosVec_apply] at hval
    have hcos_mem : ∀ j ∈ ({1, 2, 3} : Finset ℕ), lam j ∈ distinctEigenvalueFinset G := by
      intro j hj
      rw [distinctEigenvalueFinset_def, Multiset.mem_toFinset, ← G.spectrumMultiset_def,
        G.mem_spectrumMultiset_iff_exists_eigenvector]
      exact ⟨SimpleGraph.cycleCosVec 7 j, hcos_ne0 j,
        (G.mem_eigenspace_iff _ _).mpr (hcos_eig j hj)⟩
    have hlam_ord : lam 1 < lam 2 ∧ lam 2 < lam 3 ∧ lam 3 < 4 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have ha1 : 2 * Real.pi / 7 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by nlinarith⟩
      have ha2 : 4 * Real.pi / 7 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by nlinarith⟩
      have ha3 : 6 * Real.pi / 7 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by nlinarith⟩
      have hc12 := Real.strictAntiOn_cos ha1 ha2 (by nlinarith)
      have hc23 := Real.strictAntiOn_cos ha2 ha3 (by nlinarith)
      have hc_le : -1 ≤ Real.cos (6 * Real.pi / 7) := Real.neg_one_le_cos _
      have hl1 : lam 1 = -1 - 2 * Real.cos (2 * Real.pi / 7) := by
        simp only [lam, Nat.cast_one, mul_one]
      have hl2 : lam 2 = -1 - 2 * Real.cos (4 * Real.pi / 7) := by
        simp only [lam, Nat.cast_ofNat]
        rw [show 2 * Real.pi * 2 / 7 = 4 * Real.pi / 7 by ring]
      have hl3 : lam 3 = -1 - 2 * Real.cos (6 * Real.pi / 7) := by
        simp only [lam, Nat.cast_ofNat]
        rw [show 2 * Real.pi * 3 / 7 = 6 * Real.pi / 7 by ring]
      rw [hl1, hl2, hl3]
      refine ⟨by linarith [hc12], by linarith [hc23], by linarith [hc_le]⟩
    have heig4 : (4 : ℝ) ∈ distinctEigenvalueFinset G := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← distinctEigenvalues_zero_eq_degree hreg]
      exact distinctEigenvalues_mem G ⟨0, one_le_numDistinctEigenvalues G⟩
    have hspec_imp : ∀ θ ∈ distinctEigenvalueFinset G, θ = 4 ∨ P.eval θ = 0 := by
      intro θ hθ
      by_cases h4 : θ = 4
      · exact Or.inl h4
      · right
        rw [distinctEigenvalueFinset_def, Multiset.mem_toFinset, ← G.spectrumMultiset_def,
          G.mem_spectrumMultiset_iff_exists_eigenvector] at hθ
        obtain ⟨v, hv_ne, hv_eig⟩ := hθ
        have hAv : G.adjMatrix ℝ *ᵥ v = θ • v := (G.mem_eigenspace_iff θ v).mp hv_eig
        have hG1 : G.adjMatrix ℝ *ᵥ (1 : Fin 7 → ℝ) = (4 : ℝ) • (1 : Fin 7 → ℝ) := by
          ext u
          simpa using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := u)
        have hdot : (1 : Fin 7 → ℝ) ⬝ᵥ v = 0 := by
          have hsym : (1 : Fin 7 → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) =
              v ⬝ᵥ (G.adjMatrix ℝ *ᵥ (1 : Fin 7 → ℝ)) :=
            (G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm
          rw [hG1, hAv, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            dotProduct_comm v 1] at hsym
          by_contra hne
          exact h4 (mul_right_cancel₀ hne hsym)
        have hcub := cycleSevenCompl_cubic_mulVec_eq hdot
        have hpow : ∀ m : ℕ, ((G.adjMatrix ℝ) ^ m) *ᵥ v = θ ^ m • v :=
          Nat.rec (by simp) fun m ih ↦ by
            rw [pow_succ, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, ih, smul_smul,
              pow_succ']
        have hcub' : (θ ^ 3 + 2 * θ ^ 2 - θ - 1) • v = 0 := by
          change ((G.adjMatrix ℝ) ^ 3 + 2 • (G.adjMatrix ℝ) ^ 2 - G.adjMatrix ℝ - 1) *ᵥ v = 0
            at hcub
          rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
            Matrix.one_mulVec, hpow 3, hpow 2, hAv, two_smul] at hcub
          rw [← hcub]
          ext u
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        obtain ⟨u, hu⟩ := Function.ne_iff.mp hv_ne
        have hu0 := congrFun hcub' u
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hu0
        have hval : θ ^ 3 + 2 * θ ^ 2 - θ - 1 = 0 := hu0.resolve_right hu
        simpa [P] using hval
    have hlam_root : ∀ j ∈ ({1, 2, 3} : Finset ℕ), P.eval (lam j) = 0 := fun j hj ↦
      (hspec_imp (lam j) (hcos_mem j hj)).resolve_left (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> linarith [hlam_ord.1, hlam_ord.2.1, hlam_ord.2.2])
    have hlam_sub : ({lam 1, lam 2, lam 3} : Finset ℝ) ⊆ P.roots.toFinset := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot]
      rcases hr with rfl | rfl | rfl
      · exact hlam_root 1 (by simp)
      · exact hlam_root 2 (by simp)
      · exact hlam_root 3 (by simp)
    have hcard_lam : ({lam 1, lam 2, lam 3} : Finset ℝ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hlam_ord.1.ne,
          (hlam_ord.1.trans hlam_ord.2.1).ne]),
        Finset.card_pair hlam_ord.2.1.ne]
    have hroots_eq2 : P.roots.toFinset = {lam 1, lam 2, lam 3} := by
      refine (Finset.eq_of_subset_of_card_le hlam_sub ?_).symm
      rw [hcard_lam]
      exact (Multiset.toFinset_card_le _).trans (by simpa [hP_deg] using Polynomial.card_roots' P)
    have hset : distinctEigenvalueFinset G = {4, lam 1, lam 2, lam 3} := by
      ext θ
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hθ
        rcases hspec_imp θ hθ with rfl | hP
        · exact Or.inl rfl
        · right
          have hm : θ ∈ P.roots.toFinset := by
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0]
            exact hP
          rw [hroots_eq2] at hm
          simpa using hm
      · rintro (rfl | rfl | rfl | rfl)
        · exact heig4
        · exact hcos_mem 1 (by simp)
        · exact hcos_mem 2 (by simp)
        · exact hcos_mem 3 (by simp)
    have hnum : numDistinctEigenvalues G = 4 := by
      rw [numDistinctEigenvalues_def, hset,
        Finset.card_insert_of_notMem (by simp [hlam_ord.2.2.ne',
          (hlam_ord.2.1.trans hlam_ord.2.2).ne',
          ((hlam_ord.1.trans hlam_ord.2.1).trans hlam_ord.2.2).ne']),
        hcard_lam]
    have h1lt : 1 < numDistinctEigenvalues G := by omega
    have h3lt : 3 < numDistinctEigenvalues G := by omega
    have heig_mem : ∀ k : ℕ, (hk : k < 4) →
        distinctEigenvalues G ⟨k, hnum ▸ hk⟩ ∈ ({4, lam 1, lam 2, lam 3} : Finset ℝ) :=
      fun k hk ↦ hset ▸ distinctEigenvalues_mem G ⟨k, hnum ▸ hk⟩
    have hθ0_eq : distinctEigenvalues G ⟨0, by omega⟩ = 4 := by
      simpa using distinctEigenvalues_zero_eq_degree hreg
    have hθ3_lt2 : distinctEigenvalues G ⟨3, h3lt⟩ < distinctEigenvalues G ⟨2, by omega⟩ :=
      distinctEigenvalues_strictAnti G (by change (2 : ℕ) < 3; omega)
    have hθ2_lt1 : distinctEigenvalues G ⟨2, by omega⟩ < distinctEigenvalues G ⟨1, h1lt⟩ :=
      distinctEigenvalues_strictAnti G (by change (1 : ℕ) < 2; omega)
    have hθ1_lt0 : distinctEigenvalues G ⟨1, h1lt⟩ < distinctEigenvalues G ⟨0, by omega⟩ :=
      distinctEigenvalues_strictAnti G (by change (0 : ℕ) < 1; omega)
    have hθ_vals : distinctEigenvalues G ⟨1, h1lt⟩ = lam 3 ∧
        distinctEigenvalues G ⟨2, by omega⟩ = lam 2 ∧
        distinctEigenvalues G ⟨3, h3lt⟩ = lam 1 := by
      have m1 := heig_mem 1 (by omega)
      have m2 := heig_mem 2 (by omega)
      have m3 := heig_mem 3 (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2 m3
      rcases m1 with h | h | h | h <;> rcases m2 with i | i | i | i <;>
        rcases m3 with j | j | j | j <;>
        first
        | exact ⟨h, i, j⟩
        | (exfalso; linarith [hθ0_eq, hθ1_lt0, hθ2_lt1, hθ3_lt2, hlam_ord.1, hlam_ord.2.1,
            hlam_ord.2.2])
    obtain ⟨r3, hr3, hPr3⟩ := root_in_Ioo_of_poly_sign_change P (a := -2.247) (b := -2.246)
      (by norm_num) (by simp [P]; norm_num) (by simp [P]; norm_num)
    obtain ⟨r2, hr2, hPr2⟩ := root_in_Ioo_of_poly_sign_change' P (a := -0.6) (b := -0.5)
      (by norm_num) (by simp [P]; norm_num) (by simp [P]; norm_num)
    obtain ⟨r1, hr1, hPr1⟩ := root_in_Ioo_of_poly_sign_change P (a := 0.8) (b := 0.802)
      (by norm_num) (by simp [P]; norm_num) (by simp [P]; norm_num)
    have hr3_mem : r3 ∈ ({lam 1, lam 2, lam 3} : Finset ℝ) := by
      rw [← hroots_eq2, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0]; exact hPr3
    have hr2_mem : r2 ∈ ({lam 1, lam 2, lam 3} : Finset ℝ) := by
      rw [← hroots_eq2, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0]; exact hPr2
    have hr1_mem : r1 ∈ ({lam 1, lam 2, lam 3} : Finset ℝ) := by
      rw [← hroots_eq2, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0]; exact hPr1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr3_mem hr2_mem hr1_mem
    have hr_ord : r3 < r2 ∧ r2 < r1 := ⟨hr3.2.trans (by linarith [hr2.1]),
      hr2.2.trans (by linarith [hr1.1])⟩
    have hlam_r : lam 3 = r1 ∧ lam 2 = r2 ∧ lam 1 = r3 := by
      rcases hr3_mem with a | a | a <;> rcases hr2_mem with b | b | b <;>
        rcases hr1_mem with c | c | c <;>
        first
        | exact ⟨c.symm, b.symm, a.symm⟩
        | (exfalso; linarith [hr_ord.1, hr_ord.2, hlam_ord.1, hlam_ord.2.1])
    have hθ3_bnd : -2.247 < distinctEigenvalues G ⟨3, h3lt⟩ ∧
        distinctEigenvalues G ⟨3, h3lt⟩ < -2.246 := by
      rw [hθ_vals.2.2, hlam_r.2.2]; exact hr3
    have hθ1_bnd : 0.8 < distinctEigenvalues G ⟨1, h1lt⟩ ∧
        distinctEigenvalues G ⟨1, h1lt⟩ < 0.802 := by
      rw [hθ_vals.1, hlam_r.1]; exact hr1
    let θ₁ := distinctEigenvalues G ⟨1, h1lt⟩
    let θ₃ := distinctEigenvalues G ⟨3, h3lt⟩
    let printedT := -((4 : ℝ) ^ 2 + 4 * θ₃ - 3) / (4 * (θ₃ + 1))
    have hden_neg : 4 * (θ₃ + 1) < 0 := by linarith [hθ3_bnd.2]
    have hden_pos : 0 < -(4 * (θ₃ + 1)) := by linarith
    have hlt_printed : θ₁ < printedT := by
      change θ₁ < -((4 : ℝ) ^ 2 + 4 * θ₃ - 3) / (4 * (θ₃ + 1))
      rw [show -((4 : ℝ) ^ 2 + 4 * θ₃ - 3) / (4 * (θ₃ + 1)) =
          (13 + 4 * θ₃) / (-(4 * (θ₃ + 1))) by
          have hne : θ₃ + 1 ≠ 0 := by linarith
          field_simp; ring,
        lt_div_iff₀ hden_pos]
      nlinarith [hθ3_bnd.1, hθ1_bnd.2]
    have hno : ∀ j : Fin (numDistinctEigenvalues G), 0 < j.val →
        ¬ printedT ≤ distinctEigenvalues G j := by
      intro j hj hle
      have hj1 : (⟨1, h1lt⟩ : Fin (numDistinctEigenvalues G)) ≤ j := hj
      have hj_le : distinctEigenvalues G j ≤ θ₁ := (distinctEigenvalues_strictAnti G).antitone hj1
      linarith
    have hkn : kaviNewmanThreshold G 4 3 < θ₁ := by
      rw [kaviNewmanThreshold_def]
      have hlast_idx : (⟨numDistinctEigenvalues G - 1,
          Nat.sub_lt (one_le_numDistinctEigenvalues G) one_pos⟩ :
          Fin (numDistinctEigenvalues G)) = ⟨3, h3lt⟩ := Fin.ext (by dsimp; omega)
      rw [hlast_idx]
      change -((4 : ℝ) ^ 2 + 4 * θ₃ - 2 * 3) / (4 * (θ₃ + 1)) < θ₁
      rw [show -((4 : ℝ) ^ 2 + 4 * θ₃ - 2 * 3) / (4 * (θ₃ + 1)) =
          (10 + 4 * θ₃) / (-(4 * (θ₃ + 1))) by
          have hne : θ₃ + 1 ≠ 0 := by linarith
          field_simp; ring,
        div_lt_iff₀ hden_pos]
      nlinarith [hθ3_bnd.2, hθ1_bnd.1]
    exact ⟨hconn, hreg, hpwr, htri, hnum, h1lt, h3lt, hlt_printed, hno, hkn⟩

end ErratumKaviNewmanThreshold

/-! ### 3. Lovász Primal `ρ(A)` vs `λ_max(A)` (`main.tex:602-606, 633-636`) -/

section ErratumLovaszSpectralRadius

/-- The `6`-vertex graph obtained by attaching a pendant vertex `0` to vertex `1` of `K_5` on
`{1, 2, 3, 4, 5}`. -/
@[expose] def pendantK5Graph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u = 0 ∧ v = 1) ∨ (v = 0 ∧ u = 1) ∨ (u ≠ 0 ∧ v ≠ 0))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `pendantK5Graph`. -/
theorem pendantK5Graph_adj_iff (u v : Fin 6) :
    pendantK5Graph.Adj u v ↔
      u ≠ v ∧ ((u = 0 ∧ v = 1) ∨ (v = 0 ∧ u = 1) ∨ (u ≠ 0 ∧ v ≠ 0)) :=
  Iff.rfl

private lemma norm_mulVec_sq_le_spectralRadius_sq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : V → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ hA.spectralRadius ^ 2 * (x ⬝ᵥ x) := by
  let b := hA.eigenvectorBasis
  let xL : EuclideanSpace ℝ V := WithLp.toLp 2 x
  let yL : EuclideanSpace ℝ V := A.toEuclideanLin xL
  have hx_norm : ‖xL‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]; simp [xL, dotProduct, sq]
  have hy_norm : ‖yL‖ ^ 2 = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [EuclideanSpace.norm_sq_eq]; simp [yL, xL, Matrix.toLpLin_apply, dotProduct, sq]
  have hrepr_y : ∀ i : V, b.repr yL i = hA.eigenvalues i * b.repr xL i := fun i ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [yL, xL, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply]
    have hcomm := hA.star_dotProduct_mulVec_comm (⇑(b i)) x
    simp only [star_trivial] at hcomm
    rw [dotProduct_comm (A *ᵥ x), hcomm, hA.mulVec_eigenvectorBasis i, dotProduct_smul,
      smul_eq_mul]
  have hsq_x : ∑ i : V, (b.repr xL i) ^ 2 = x ⬝ᵥ x := by
    rw [← hx_norm, ← b.repr.norm_map xL, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hsq_y : ∑ i : V, (b.repr yL i) ^ 2 = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← hy_norm, ← b.repr.norm_map yL, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hρ : ∀ i : V, hA.eigenvalues i ^ 2 ≤ hA.spectralRadius ^ 2 := fun i ↦ by
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    have hi : hA.eigenvalues i = hA.eigenvalues₀ (e.symm i) := by
      have h := hA.eigenvalues_apply_equivOfCardEq (e.symm i)
      simpa [e] using h
    have hle := hA.abs_eigenvalues₀_le_spectralRadius (e.symm i)
    rw [← hi] at hle
    calc hA.eigenvalues i ^ 2 = |hA.eigenvalues i| ^ 2 := (sq_abs _).symm
      _ ≤ hA.spectralRadius ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [← hsq_y, ← hsq_x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hrepr_y i, mul_pow]
  exact mul_le_mul_of_nonneg_right (hρ i) (sq_nonneg _)

/-- **Erratum 3 (`main.tex:602-606, 633-636`)**:
1. On `pendantK5Graph` (`K_5` with one pendant vertex `0` attached to `1`), `ϑ(G) = 2`, whereas
   every `A ∈ LovaszPrimalSet G` has `2 < √5 ≤ hA.spectralRadius`.
2. On `C_6 = cycleGraph 6` with optimal `2`-minor polynomial `minorPolyTwo 2 1 (-1)`,
   `minorPolyTrace C_6 f_2 = 2`, whereas `primalMinorMatrix C_6 f_2` has eigenvalue `-4`, so
   `4 ≤ hA_2.spectralRadius ≠ minorPolyTrace C_6 f_2`. -/
theorem erratum_lovasz_primal_spectralRadius :
    (pendantK5Graph.Connected ∧ pendantK5Graph.lovaszTheta = 2 ∧
      ∀ A ∈ LovaszPrimalSet pendantK5Graph, ∀ hA : A.IsHermitian,
        (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 ≤ hA.spectralRadius) ∧
    (let C6 := cycleGraph 6
    let f := minorPolyTwo 2 1 (-1)
    let hA2 := primalMinorMatrix_isHermitian C6 f
    IsMinorPolyFeasible C6 2 f ∧ minorPolyTrace C6 f = 2 ∧
      4 ≤ hA2.spectralRadius ∧ hA2.spectralRadius ≠ minorPolyTrace C6 f) := by
  refine ⟨?_, ?_⟩
  · have hconn : pendantK5Graph.Connected := by
      have h1 : ∀ v : Fin 6, pendantK5Graph.Reachable 1 v := fun v ↦ by
        have hv : v = 1 ∨ pendantK5Graph.Adj 1 v := by
          fin_cases v <;> simp [pendantK5Graph_adj_iff]
        rcases hv with rfl | h1v
        · exact SimpleGraph.Reachable.refl 1
        · exact h1v.reachable
      exact ⟨fun u v ↦ (h1 u).symm.trans (h1 v)⟩
    have hlb : (2 : ℝ) ≤ pendantK5Graph.lovaszTheta := by
      let S : Finset (Fin 6) := {0, 2}
      have hS : pendantK5Graph.IsIndepSet (S : Set (Fin 6)) := by
        intro u hu v hv _
        simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [pendantK5Graph_adj_iff]
      have h2 : (2 : ℝ) ≤ (pendantK5Graph.indepNum : ℝ) := by
        exact_mod_cast (by decide : S.card = 2) ▸ hS.card_le_indepNum
      exact h2.trans pendantK5Graph.indepNum_le_lovaszTheta
    have hub : pendantK5Graph.lovaszTheta ≤ 2 := by
      let x : Fin 6 → ℝ := ![1, 1, -1, -1, -1, -1]
      let A0 : Matrix (Fin 6) (Fin 6) ℝ := (2 : ℝ) • 1 - Matrix.of fun u v ↦ x u * x v
      have hA0_symm : A0.IsSymm := Matrix.IsSymm.ext fun u v ↦ by
        simp [A0, Matrix.one_apply, eq_comm, mul_comm]
      have hA0_mem : A0 ∈ LovaszPrimalSet pendantK5Graph := by
        rw [mem_lovaszPrimalSet_iff]
        refine ⟨hA0_symm, fun u ↦ ?_, fun u v hnadj ↦ ?_⟩
        · fin_cases u <;> simp [A0, x] <;> norm_num
        · fin_cases u <;> fin_cases v <;>
            first
            | exact absurd (by rw [pendantK5Graph_adj_iff]; decide : pendantK5Graph.Adj _ _)
                hnadj
            | (simp only [A0, x, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
                  Matrix.of_apply, smul_eq_mul]; norm_num)
      have hA0_herm : A0.IsHermitian := hA0_symm.isHermitian
      have hpsd : ((2 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) - A0).PosSemidef := by
        have hM : (2 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) - A0 =
            Matrix.of fun u v ↦ x u * x v := by
          ext u v; simp [A0]
        rw [hM]
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          ((Matrix.IsSymm.ext fun u v ↦ by simp [mul_comm]).isHermitian) fun y ↦ ?_
        have hquad : star y ⬝ᵥ (Matrix.of (fun u v : Fin 6 ↦ x u * x v) *ᵥ y) =
            (∑ u : Fin 6, x u * y u) ^ 2 := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, sq]
          calc ∑ u : Fin 6, y u * ∑ v : Fin 6, x u * x v * y v
              = ∑ u : Fin 6, (x u * y u) * ∑ v : Fin 6, x v * y v := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ ↦ by ring
            _ = (∑ u : Fin 6, x u * y u) * (∑ v : Fin 6, x v * y v) := by
                rw [← Finset.sum_mul]
        rw [hquad]
        exact sq_nonneg _
      have hmax_le : hA0_herm.maxEigenvalue ≤ 2 := by
        rw [Matrix.IsHermitian.maxEigenvalue_def]
        have hray := hpsd.dotProduct_mulVec_nonneg
        let e : Fin 6 ≃ Fin 6 := Fintype.equivOfCardEq (Fintype.card_fin 6)
        let i0 : Fin 6 := e ⟨0, by decide⟩
        let v := hA0_herm.eigenvectorBasis i0
        have hv_eig : A0 *ᵥ ⇑v = hA0_herm.eigenvalues i0 • ⇑v := hA0_herm.mulVec_eigenvectorBasis i0
        have hi0 : hA0_herm.eigenvalues i0 = hA0_herm.eigenvalues₀ ⟨0, by decide⟩ :=
          hA0_herm.eigenvalues_apply_equivOfCardEq ⟨0, by decide⟩
        have hv_norm : ‖v‖ = 1 := hA0_herm.eigenvectorBasis.orthonormal.1 i0
        have hvv : (⇑v) ⬝ᵥ (⇑v) = 1 := by
          have hsq : ‖v‖ ^ 2 = (⇑v) ⬝ᵥ (⇑v) := by
            rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
          rw [← hsq, hv_norm, one_pow]
        have hq := hray (⇑v)
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, hv_eig, hi0, hvv, mul_one] at hq
        linarith
      exact (lovaszTheta_le_maxEigenvalue hA0_mem hA0_herm).trans hmax_le
    refine ⟨hconn, le_antisymm hub hlb, fun A hA_mem hA ↦ ?_⟩
    have h2lt : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    refine ⟨h2lt, ?_⟩
    have hA_spec := (mem_lovaszPrimalSet_iff.mp hA_mem).2
    let e0 : Fin 6 → ℝ := Pi.single 0 1
    have he0_norm : e0 ⬝ᵥ e0 = 1 := by simp [e0]
    have hAe0_vec : A *ᵥ e0 = fun u ↦ A u 0 := by
      ext u
      simp [e0, Matrix.mulVec]
    have hAe0 : (A *ᵥ e0) ⬝ᵥ (A *ᵥ e0) = ∑ u : Fin 6, A u 0 ^ 2 := by
      rw [hAe0_vec]
      simp [dotProduct, sq]
    have h5_le : 5 ≤ (A *ᵥ e0) ⬝ᵥ (A *ᵥ e0) := by
      rw [hAe0, Fin.sum_univ_six]
      have h00 : A 0 0 = 1 := hA_spec.1 0
      have h20 : A 2 0 = 1 := hA_spec.2 2 0 (by simp [pendantK5Graph_adj_iff])
      have h30 : A 3 0 = 1 := hA_spec.2 3 0 (by simp [pendantK5Graph_adj_iff])
      have h40 : A 4 0 = 1 := hA_spec.2 4 0 (by simp [pendantK5Graph_adj_iff])
      have h50 : A 5 0 = 1 := hA_spec.2 5 0 (by simp [pendantK5Graph_adj_iff])
      rw [h00, h20, h30, h40, h50]
      nlinarith [sq_nonneg (A 1 0)]
    have hbound := norm_mulVec_sq_le_spectralRadius_sq hA e0
    rw [he0_norm, mul_one] at hbound
    have h5ρ : (5 : ℝ) ≤ hA.spectralRadius ^ 2 := h5_le.trans hbound
    rw [← Real.sqrt_sq hA.spectralRadius_nonneg]
    exact Real.sqrt_le_sqrt h5ρ
  · intro C6 f hA2
    have hreg : C6.IsRegularOfDegree 2 := SimpleGraph.isRegularOfDegree_cycleGraph (by omega)
    have hθ0 : distinctEigenvalues C6 ⟨0, one_le_numDistinctEigenvalues C6⟩ = 2 := by
      simpa using distinctEigenvalues_zero_eq_degree hreg
    have hspec : ∀ i : Fin (numDistinctEigenvalues C6),
        distinctEigenvalues C6 i ∈ ({2, 1, -1, -2} : Set ℝ) := fun i ↦ by
      have hm := distinctEigenvalues_mem C6 i
      rw [distinctEigenvalueFinset_def, Multiset.mem_toFinset,
        SimpleGraph.mem_roots_charpoly_cycleGraph_iff (by omega : 3 ≤ 6)] at hm
      obtain ⟨j, hj, hj_eq⟩ := hm
      rw [← hj_eq]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · left; norm_num
      · right; left
        rw [show (2 * Real.pi * ↑(1 : ℕ) / ↑(6 : ℕ) : ℝ) = Real.pi / 3 by push_cast; ring,
          Real.cos_pi_div_three]; norm_num
      · right; right; left
        rw [show (2 * Real.pi * ↑(2 : ℕ) / ↑(6 : ℕ) : ℝ) = 2 * Real.pi / 3 by push_cast; ring,
          cos_two_pi_div_three]; norm_num
      · right; right; right
        rw [show (2 * Real.pi * ↑(3 : ℕ) / ↑(6 : ℕ) : ℝ) = Real.pi by push_cast; ring,
          Real.cos_pi]; norm_num
    have hf_feas : IsMinorPolyFeasible C6 2 f := by
      rw [isMinorPolyFeasible_def]
      refine ⟨natDegree_minorPolyTwo_le _ _ _, by simp [f, hθ0]; norm_num, fun i ↦ ?_⟩
      simp only [f, eval_minorPolyTwo]
      rcases hspec i with h | h | h | h <;> rw [h] <;> norm_num
    have htr : minorPolyTrace C6 f = 2 := by
      have hex : ∀ x : ℝ, f.eval x = (3 : ℝ)⁻¹ * ((x - 1) * (x - (-1))) := fun x ↦ by
        simp [f, eval_minorPolyTwo]; ring
      rw [minorPolyTrace_eq_sum]
      simp_rw [hex]
      have heval_sum : ∑ i : Fin (numDistinctEigenvalues C6),
            (C6.eigenvalueMultiplicity (distinctEigenvalues C6 i) : ℝ) *
              ((3 : ℝ)⁻¹ * ((distinctEigenvalues C6 i - 1) *
                (distinctEigenvalues C6 i - (-1)))) =
          (3 : ℝ)⁻¹ * (∑ i : Fin (numDistinctEigenvalues C6),
            (C6.eigenvalueMultiplicity (distinctEigenvalues C6 i) : ℝ) *
              distinctEigenvalues C6 i ^ 2 -
            ∑ i : Fin (numDistinctEigenvalues C6),
              (C6.eigenvalueMultiplicity (distinctEigenvalues C6 i) : ℝ)) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [heval_sum, sum_eigenvalueMultiplicity_mul_sq_eq hreg,
        show ∑ i : Fin (numDistinctEigenvalues C6),
          (C6.eigenvalueMultiplicity (distinctEigenvalues C6 i) : ℝ) = (6 : ℝ) from by
          exact_mod_cast sum_eigenvalueMultiplicity_eq_card C6]
      norm_num
    let v : Fin 6 → ℝ := ![1, -1, 1, -1, 1, -1]
    have hv_eig : C6.adjMatrix ℝ *ᵥ v = (-2 : ℝ) • v := by
      ext i
      rw [SimpleGraph.adjMatrix_mulVec_cycleGraph_apply (by omega)]
      fin_cases i <;> simp [v] <;> norm_num
    have hv_pow : ∀ m : ℕ, ((C6.adjMatrix ℝ) ^ m) *ᵥ v = (-2 : ℝ) ^ m • v :=
      Nat.rec (by simp) fun m ih ↦ by
        rw [pow_succ, ← Matrix.mulVec_mulVec, hv_eig, Matrix.mulVec_smul, ih, smul_smul,
          pow_succ']
    have hfv : Polynomial.aeval (C6.adjMatrix ℝ) f *ᵥ v = v := by
      have hf_eq : f = Polynomial.C (3⁻¹ : ℝ) * (Polynomial.X ^ 2 - 1) := by
        simp only [f, minorPolyTwo_def]
        refine congrArg₂ (· * ·) (congrArg Polynomial.C (by norm_num)) ?_
        simp only [map_one, map_neg]
        ring
      rw [hf_eq, ← Polynomial.smul_eq_C_mul, map_smul, map_sub, map_pow, Polynomial.aeval_X,
        map_one, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hv_pow 2]
      ext i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hv_sum : (∑ j : Fin 6, v j) = 0 := by
      rw [Fin.sum_univ_six]; simp [v]
    have hJv : Matrix.of (fun _ _ : Fin 6 ↦ (1 : ℝ)) *ᵥ v = 0 := by
      ext i; simp [Matrix.mulVec, dotProduct, hv_sum]
    let A2 := primalMinorMatrix C6 f
    have hA2v : A2 *ᵥ v = (-4 : ℝ) • v := by
      dsimp only [A2]
      rw [primalMinorMatrix_def, Matrix.add_mulVec, Matrix.sub_mulVec, hJv,
        Matrix.smul_mulVec, hfv, Matrix.smul_mulVec, Matrix.one_mulVec, htr, zero_sub,
        Fintype.card_fin]
      ext i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hv_norm : v ⬝ᵥ v = 6 := by
      simp [v, dotProduct, Fin.sum_univ_six]; norm_num
    have hbound := norm_mulVec_sq_le_spectralRadius_sq hA2 v
    rw [hA2v, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hv_norm] at hbound
    have h16 : (16 : ℝ) ≤ hA2.spectralRadius ^ 2 := by linarith
    have h4le : 4 ≤ hA2.spectralRadius := by
      rw [← Real.sqrt_sq hA2.spectralRadius_nonneg,
        show (4 : ℝ) = Real.sqrt 16 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h16
    exact ⟨hf_feas, htr, h4le, by linarith⟩

end ErratumLovaszSpectralRadius

/-! ### 4. Even Cycle `ϑ(C_6) = 3 ≠ 2` (`main.tex:663`) -/

section ErratumEvenCycle

/-- **Erratum 4 (`main.tex:663`)**: `(cycleGraph 6).lovaszTheta = 3 ≠ 2`, refuting the printed
formula `ϑ(C_n) = 2` for even `n`. -/
theorem erratum_lovaszTheta_even_cycle :
    (cycleGraph 6).lovaszTheta = 3 ∧ (cycleGraph 6).lovaszTheta ≠ 2 := by
  have h := lovaszTheta_cycleGraph_even (n := 6) (by omega) ⟨3, rfl⟩
  norm_num at h
  exact ⟨h, by linarith⟩

end ErratumEvenCycle

/-! ### 5. Shannon Polynomial Support Cardinality vs Multiplicity Sum (`main.tex:813`) -/

section ErratumShannonSupport

/-- **Erratum 5 (`main.tex:813`)**: on `C_5 = cycleGraph 5` (`1`-partially walk-regular with `3`
distinct eigenvalues), every `IsShannonPolyFeasible C_5 1 I s` satisfies
`|{i | s(θ_i) ≠ 0}| = 2 < √5 = Θ(C_5)`, and `greedyShannonPoly C_5 1` has rank `3 ≠ 2`. -/
theorem erratum_shannonPoly_supportCard :
    let C5 := cycleGraph 5
    C5.IsPartiallyWalkRegular 1 ∧
      numDistinctEigenvalues C5 = 3 ∧
      (∀ (I : Finset (Fin (numDistinctEigenvalues C5))) (s : ℝ[X]),
        IsShannonPolyFeasible C5 1 I s →
          (Finset.univ.filter fun i : Fin (numDistinctEigenvalues C5) ↦
            s.eval (distinctEigenvalues C5 i) ≠ 0).card = 2 ∧
          ((Finset.univ.filter fun i : Fin (numDistinctEigenvalues C5) ↦
            s.eval (distinctEigenvalues C5 i) ≠ 0).card : ℝ) <
            (C5.graphPower 1).shannonCapacity) ∧
      (Polynomial.aeval (C5.adjMatrix ℝ) (greedyShannonPoly C5 1)).rank = 3 ∧
      (Polynomial.aeval (C5.adjMatrix ℝ) (greedyShannonPoly C5 1)).rank ≠ 2 := by
  intro C5
  have hpwr : C5.IsPartiallyWalkRegular 1 := SimpleGraph.isPartiallyWalkRegular_cycleGraph 5 1
  let e0 : ℝ := 2
  let e1 : ℝ := 2 * Real.cos (2 * Real.pi / 5)
  let e2 : ℝ := 2 * Real.cos (4 * Real.pi / 5)
  have hpi : 0 < Real.pi := Real.pi_pos
  have he_ord : e2 < e1 ∧ e1 < e0 := by
    have ha0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, hpi.le⟩
    have ha1 : 2 * Real.pi / 5 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by nlinarith⟩
    have ha2 : 4 * Real.pi / 5 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by nlinarith⟩
    have hc01 := Real.strictAntiOn_cos ha0 ha1 (by positivity)
    have hc12 := Real.strictAntiOn_cos ha1 ha2 (by nlinarith)
    dsimp [e0, e1, e2]
    rw [Real.cos_zero] at hc01
    constructor <;> linarith
  have hset : distinctEigenvalueFinset C5 = {e0, e1, e2} := by
    ext θ
    rw [distinctEigenvalueFinset_def, Multiset.mem_toFinset,
      SimpleGraph.mem_roots_charpoly_cycleGraph_iff (by omega : 3 ≤ 5)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · left; simp [e0]
      · right; left; simp [e1]
      · right; right; simp [e2]; ring
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, by simp [e0]⟩
      · exact ⟨1, by omega, by simp [e1]⟩
      · exact ⟨2, by omega, by simp [e2]; ring⟩
  have hnum : numDistinctEigenvalues C5 = 3 := by
    rw [numDistinctEigenvalues_def, hset,
      Finset.card_insert_of_notMem (by simp [he_ord.2.ne', (he_ord.1.trans he_ord.2).ne']),
      Finset.card_pair he_ord.1.ne']
  have hc5_cap := cycleGraph_five_shannonCapacity.2.2.2.2
  have h2lt : (2 : ℝ) < (C5.graphPower 1).shannonCapacity := by
    rw [C5.graphPower_one, hc5_cap, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have heval_card : ∀ (I : Finset (Fin (numDistinctEigenvalues C5))) (s : ℝ[X]),
      IsShannonPolyFeasible C5 1 I s →
        (Finset.univ.filter fun i : Fin (numDistinctEigenvalues C5) ↦
          s.eval (distinctEigenvalues C5 i) ≠ 0).card = 2 ∧
        ((Finset.univ.filter fun i : Fin (numDistinctEigenvalues C5) ↦
          s.eval (distinctEigenvalues C5 i) ≠ 0).card : ℝ) <
          (C5.graphPower 1).shannonCapacity := by
    intro I s hs
    have hfilt : (Finset.univ.filter fun i : Fin (numDistinctEigenvalues C5) ↦
        s.eval (distinctEigenvalues C5 i) ≠ 0) = Finset.univ \ I := by
      ext i
      simp [hs.eval_eq_zero_iff i]
    have hcard_eq : (Finset.univ \ I).card = 2 := by
      have hsub := Finset.card_sdiff_add_card_inter Finset.univ I
      have hinter : Finset.univ ∩ I = I := Finset.univ_inter I
      have hI := ((isShannonPolyFeasible_def _ _ _ _).mp hs).1
      have huniv : (Finset.univ : Finset (Fin (numDistinctEigenvalues C5))).card = 3 := by
        simp [hnum]
      rw [hinter, huniv] at hsub
      omega
    rw [hfilt, hcard_eq]
    exact ⟨rfl, h2lt⟩
  have hreg : C5.IsRegularOfDegree 2 := SimpleGraph.isRegularOfDegree_cycleGraph (by omega)
  have h0_eq : distinctEigenvalues C5 ⟨0, by omega⟩ = e0 := by
    simpa [e0] using distinctEigenvalues_zero_eq_degree hreg
  have hlt21 : distinctEigenvalues C5 ⟨2, by omega⟩ < distinctEigenvalues C5 ⟨1, by omega⟩ :=
    distinctEigenvalues_strictAnti C5 (by change (1 : ℕ) < 2; omega)
  have hlt10 : distinctEigenvalues C5 ⟨1, by omega⟩ < distinctEigenvalues C5 ⟨0, by omega⟩ :=
    distinctEigenvalues_strictAnti C5 (by change (0 : ℕ) < 1; omega)
  have h1_eq : distinctEigenvalues C5 ⟨1, by omega⟩ = e1 := by
    have hm1 := distinctEigenvalues_mem C5 ⟨1, by omega⟩
    have hm2 := distinctEigenvalues_mem C5 ⟨2, by omega⟩
    rw [hset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with g | g | g <;> rcases hm2 with h | h | h <;>
      first | exact g | (exfalso; linarith [h0_eq, hlt21, hlt10, he_ord.1, he_ord.2])
  have h2_eq : distinctEigenvalues C5 ⟨2, by omega⟩ = e2 := by
    have hm2 := distinctEigenvalues_mem C5 ⟨2, by omega⟩
    rw [hset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm2
    rcases hm2 with h | h | h <;>
      first | exact h | (exfalso; linarith [h0_eq, h1_eq, hlt21, hlt10, he_ord.1, he_ord.2])
  have hm0 : C5.eigenvalueMultiplicity e0 = 1 := by
    have hc : C5.Connected := SimpleGraph.connected_cycleGraph_add_one
    rw [← h0_eq, distinctEigenvalues_zero_eq_max, ← C5.adjSpectralRadius_eq_adjEigenvalues_zero]
    exact hc.eigenvalueMultiplicity_adjSpectralRadius
  have hm1 : C5.eigenvalueMultiplicity e1 = 2 := by
    rw [← SimpleGraph.finrank_adjEuclideanEigenspace_eq_eigenvalueMultiplicity,
      show e1 = 2 * Real.cos (2 * Real.pi * ↑(1 : ℕ) / ↑(5 : ℕ)) by dsimp [e1]; push_cast; ring]
    exact SimpleGraph.finrank_adjEuclideanEigenspace_cycleGraph_cos
      (n := 5) (j := 1) (by omega) (by omega) (by omega)
  have hm2 : C5.eigenvalueMultiplicity e2 = 2 := by
    rw [← SimpleGraph.finrank_adjEuclideanEigenspace_eq_eigenvalueMultiplicity,
      show e2 = 2 * Real.cos (2 * Real.pi * ↑(2 : ℕ) / ↑(5 : ℕ)) by dsimp [e2]; ring]
    exact SimpleGraph.finrank_adjEuclideanEigenspace_cycleGraph_cos
      (n := 5) (j := 2) (by omega) (by omega) (by omega)
  have he1_pos : 0 < e1 := by
    dsimp [e1]
    have hcos_pos : 0 < Real.cos (2 * Real.pi / 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by nlinarith⟩
    linarith
  have htr1 : monicSubsetTrace C5 {⟨1, by omega⟩} ≠ 0 := by
    rw [monicSubsetTrace_def]
    simp_rw [eval_monicSubsetPoly, Finset.prod_singleton, mul_sub, Finset.sum_sub_distrib,
      sum_eigenvalueMultiplicity_mul_eq_zero, ← Finset.sum_mul, h1_eq]
    have hcard5 : ∑ i : Fin (numDistinctEigenvalues C5),
        (C5.eigenvalueMultiplicity (distinctEigenvalues C5 i) : ℝ) = 5 := by
      exact_mod_cast (sum_eigenvalueMultiplicity_eq_card C5).trans (Fintype.card_fin 5)
    rw [hcard5, zero_sub, neg_ne_zero]
    linarith
  let I1 := greedyShannonIndexSet C5 1
  let sc := Polynomial.C (monicSubsetTrace C5 {⟨1, by omega⟩})⁻¹ *
    monicSubsetPoly C5 {⟨1, by omega⟩}
  have hsc_feas : IsShannonPolyFeasible C5 1 {⟨1, by omega⟩} sc := by
    rw [isShannonPolyFeasible_def]
    refine ⟨Finset.card_singleton _, ⟨(monicSubsetTrace C5 {⟨1, by omega⟩})⁻¹, rfl⟩, ?_⟩
    have htr_sum : ∑ j : Fin (numDistinctEigenvalues C5),
          (C5.eigenvalueMultiplicity (distinctEigenvalues C5 j) : ℝ) *
            sc.eval (distinctEigenvalues C5 j) =
        (monicSubsetTrace C5 {⟨1, by omega⟩})⁻¹ * monicSubsetTrace C5 {⟨1, by omega⟩} := by
      calc ∑ j : Fin (numDistinctEigenvalues C5),
              (C5.eigenvalueMultiplicity (distinctEigenvalues C5 j) : ℝ) *
                sc.eval (distinctEigenvalues C5 j)
          = ∑ j : Fin (numDistinctEigenvalues C5),
              (monicSubsetTrace C5 {⟨1, by omega⟩})⁻¹ *
                ((C5.eigenvalueMultiplicity (distinctEigenvalues C5 j) : ℝ) *
                  (monicSubsetPoly C5 {⟨1, by omega⟩}).eval (distinctEigenvalues C5 j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [sc, Polynomial.eval_mul, Polynomial.eval_C]
            ring
        _ = (monicSubsetTrace C5 {⟨1, by omega⟩})⁻¹ * monicSubsetTrace C5 {⟨1, by omega⟩} := by
            rw [← Finset.mul_sum, ← monicSubsetTrace_def]
    rw [htr_sum, inv_mul_cancel₀ htr1]
  have hsp := greedyShannonPoly_isShannonPolynomial C5 (k := 1) (by omega)
  have hle2 : 2 ≤ ∑ i ∈ I1, C5.eigenvalueMultiplicity (distinctEigenvalues C5 i) := by
    have hopt := ((isShannonPolynomial_def _ _ _ _).mp hsp).2 {⟨1, by omega⟩} sc hsc_feas
    simpa [Finset.sum_singleton, h1_eq, hm1] using hopt
  have hI1_card : I1.card = 1 := greedyShannonIndexSet_card C5 (by omega)
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hI1_card
  have hm_le2 : ∀ i : Fin (numDistinctEigenvalues C5),
      C5.eigenvalueMultiplicity (distinctEigenvalues C5 i) ≤ 2 := fun i ↦ by
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with h | h | h
    · rw [show i = ⟨0, by omega⟩ from Fin.ext h, h0_eq, hm0]; omega
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h, h1_eq, hm1]
    · rw [show i = ⟨2, by omega⟩ from Fin.ext h, h2_eq, hm2]
  have hsum2 : ∑ i ∈ I1, C5.eigenvalueMultiplicity (distinctEigenvalues C5 i) = 2 := by
    rw [hi0, Finset.sum_singleton] at hle2 ⊢
    exact le_antisymm (hm_le2 i0) hle2
  have hrank := (shannonCapacity_graphPower_le_greedyShannonPoly hpwr (k := 1) (by omega)).2.2
  rw [Fintype.card_fin, hsum2] at hrank
  exact ⟨hpwr, hnum, heval_card, hrank, by rw [hrank]; decide⟩

end ErratumShannonSupport

/-! ### 6. SRG `τ` Formula and `haemersMinRank` on `K_{3,3}` (`main.tex:831, 837`) -/

section ErratumSRGMinRank

/-- **Erratum 6 (`main.tex:831, 837`)**: on `K_{3,3} = completeBipartiteGraph (Fin 3) (Fin 3)`
(`IsSRGWith 6 3 0 3` with `μ = k = 3`, so `θ = 0`):
1. The printed formula `(ℓ - μ + √Δ) / 2` returns `0 ≠ -3 = srgEigNeg 3 0 3`.
2. `min (1 + m(θ)) (1 + m(τ)) = min 5 2 = 2 < 3 ≤ haemersMinRank ℝ K_{3,3}`, refuting the
   unqualified bound `R(G) ≤ min(1 + m(θ), 1 + m(τ))` when `μ = k`. -/
theorem erratum_srg_tau_and_minRank :
    let K33 := completeBipartiteGraph (Fin 3) (Fin 3)
    let _ : DecidableRel K33.Adj := Classical.decRel K33.Adj
    K33.IsSRGWith 6 3 0 3 ∧
      ((0 : ℝ) - 3 + Real.sqrt (SimpleGraph.srgDiscriminant 3 0 3)) / 2 = 0 ∧
      SimpleGraph.srgEigNeg 3 0 3 = -3 ∧
      ((0 : ℝ) - 3 + Real.sqrt (SimpleGraph.srgDiscriminant 3 0 3)) / 2 ≠
        SimpleGraph.srgEigNeg 3 0 3 ∧
      K33.eigenvalueMultiplicity (SimpleGraph.srgEigPos 3 0 3) = 4 ∧
      K33.eigenvalueMultiplicity (SimpleGraph.srgEigNeg 3 0 3) = 1 ∧
      min (1 + K33.eigenvalueMultiplicity (SimpleGraph.srgEigPos 3 0 3))
        (1 + K33.eigenvalueMultiplicity (SimpleGraph.srgEigNeg 3 0 3)) = 2 ∧
      3 ≤ haemersMinRank ℝ K33 ∧
      ¬ (haemersMinRank ℝ K33 ≤
        min (1 + K33.eigenvalueMultiplicity (SimpleGraph.srgEigPos 3 0 3))
          (1 + K33.eigenvalueMultiplicity (SimpleGraph.srgEigNeg 3 0 3))) := by
  classical
  intro K33
  have hSRG : K33.IsSRGWith 6 3 0 3 := by
    refine ⟨by simp, fun v ↦ ?_, fun u v hadj ↦ ?_, fun u v hne hnadj ↦ ?_⟩
    · rw [← K33.card_neighborFinset_eq_degree]
      rcases v with a | b
      · rw [show K33.neighborFinset (Sum.inl a) = Finset.univ.image Sum.inr from by
            ext w; rcases w with _ | _ <;> simp [K33],
          Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      · rw [show K33.neighborFinset (Sum.inr b) = Finset.univ.image Sum.inl from by
            ext w; rcases w with _ | _ <;> simp [K33],
          Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    · rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨w, hw⟩ ↦ ?_⟩
      rw [SimpleGraph.mem_commonNeighbors] at hw
      rcases u with _ | _ <;> rcases v with _ | _ <;> rcases w with _ | _ <;>
        simp [K33] at hadj hw
    · rcases u with a | a <;> rcases v with b | b
      · refine (Fintype.card_congr (α := ↑(K33.commonNeighbors (Sum.inl a) (Sum.inl b)))
          (β := Fin 3)
          { toFun := fun ⟨w, hw⟩ ↦ match w with
              | Sum.inl c => False.elim (by
                  dsimp only [K33] at hw
                  rw [SimpleGraph.mem_commonNeighbors, completeBipartiteGraph_adj] at hw
                  simp at hw)
              | Sum.inr c => c
            invFun := fun c ↦ ⟨Sum.inr c, by
              dsimp only [K33]
              rw [SimpleGraph.mem_commonNeighbors, completeBipartiteGraph_adj]
              simp⟩
            left_inv := fun ⟨w, hw⟩ ↦ by
              rcases w with c | c
              · dsimp only [K33] at hw
                rw [SimpleGraph.mem_commonNeighbors, completeBipartiteGraph_adj] at hw
                simp at hw
              · rfl
            right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin 3)
      · simp [K33, completeBipartiteGraph_adj] at hnadj
      · simp [K33, completeBipartiteGraph_adj] at hnadj
      · refine (Fintype.card_congr (α := ↑(K33.commonNeighbors (Sum.inr a) (Sum.inr b)))
          (β := Fin 3)
          { toFun := fun ⟨w, hw⟩ ↦ match w with
              | Sum.inl c => c
              | Sum.inr c => False.elim (by
                  dsimp only [K33] at hw
                  rw [SimpleGraph.mem_commonNeighbors, completeBipartiteGraph_adj] at hw
                  simp at hw)
            invFun := fun c ↦ ⟨Sum.inl c, by
              dsimp only [K33]
              rw [SimpleGraph.mem_commonNeighbors, completeBipartiteGraph_adj]
              simp⟩
            left_inv := fun ⟨w, hw⟩ ↦ by
              rcases w with c | c
              · rfl
              · dsimp only [K33] at hw
                rw [SimpleGraph.mem_commonNeighbors, completeBipartiteGraph_adj] at hw
                simp at hw
            right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin 3)
  have hdisc : SimpleGraph.srgDiscriminant 3 0 3 = 9 := by
    rw [SimpleGraph.srgDiscriminant_def]; norm_num
  have hsqrt : Real.sqrt (SimpleGraph.srgDiscriminant 3 0 3) = 3 := by
    rw [hdisc, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpos : SimpleGraph.srgEigPos 3 0 3 = 0 := by
    rw [SimpleGraph.srgEigPos_def, hsqrt]; norm_num
  have hneg : SimpleGraph.srgEigNeg 3 0 3 = -3 := by
    rw [SimpleGraph.srgEigNeg_def, hsqrt]; norm_num
  have hprint : ((0 : ℝ) - 3 + Real.sqrt (SimpleGraph.srgDiscriminant 3 0 3)) / 2 = 0 := by
    rw [hsqrt]; norm_num
  have hsum := hSRG.sum_eigenvalueMultiplicity (by omega : 0 < 3) (by omega : 3 + 1 < 6)
  have htr := hSRG.trace_eigenvalueMultiplicity_eq (by omega : 0 < 3) (by omega : 3 + 1 < 6)
  rw [hpos, hneg] at hsum htr
  norm_num at htr
  have hm_neg_real : (K33.eigenvalueMultiplicity (-3) : ℝ) = 1 := by linarith
  have hm_neg : K33.eigenvalueMultiplicity (SimpleGraph.srgEigNeg 3 0 3) = 1 := by
    rw [hneg]; exact_mod_cast hm_neg_real
  have hm_pos : K33.eigenvalueMultiplicity (SimpleGraph.srgEigPos 3 0 3) = 4 := by
    have hmn : K33.eigenvalueMultiplicity (-3) = 1 := hneg ▸ hm_neg
    rw [hpos]
    omega
  have hmin2 : min (1 + K33.eigenvalueMultiplicity (SimpleGraph.srgEigPos 3 0 3))
      (1 + K33.eigenvalueMultiplicity (SimpleGraph.srgEigNeg 3 0 3)) = 2 := by
    rw [hm_pos, hm_neg]; decide
  have hrank3 : 3 ≤ haemersMinRank ℝ K33 := by
    let S : Finset (Fin 3 ⊕ Fin 3) := {Sum.inl 0, Sum.inl 1, Sum.inl 2}
    have hS : K33.IsIndepSet (S : Set (Fin 3 ⊕ Fin 3)) := by
      intro u hu v hv _ hadj
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp [K33] at hadj
    have hS_card : S.card = 3 := by decide
    have h3_ind : 3 ≤ K33.indepNum := by
      calc (3 : ℕ) = S.card := hS_card.symm
        _ ≤ K33.indepNum := hS.card_le_indepNum
    obtain ⟨B, hB, hr⟩ := exists_fitsGraph_haemersMinRank ℝ K33
    rw [← hr]
    exact h3_ind.trans (indepNum_le_rank_of_fitsGraph hB)
  refine ⟨hSRG, hprint, hneg, ?_, hm_pos, hm_neg, hmin2, hrank3, ?_⟩
  · rw [hprint, hneg]; norm_num
  · rw [hmin2]; omega

end ErratumSRGMinRank

/-! ### 7. Table 2 Row `k = 1`: `tr f_1` and `Θ(G^1)` on Coxeter (`main.tex:547`) -/

section ErratumTableTwoK1

/-- **Erratum 7 (`main.tex:547`, Table 2 row `k = 1`)**: for `coxeterGraph`, the exact
`1`-minor polynomial trace is `4 + 6√2 ≈ 12.485281...`, which strictly exceeds (and differs from)
the printed `12.4852` entry in both the `tr f_1` and `Θ(G^1)` columns; moreover
`α_1(C) = 12 < 4 + 6√2`, so equality `Θ(C) = 12.4852` is unproved. -/
theorem erratum_coxeter_table2_k1 :
    minorPolyTrace coxeterGraph coxeterMinorPolyOne = 4 + 6 * Real.sqrt 2 ∧
      (12.4852 : ℝ) < 4 + 6 * Real.sqrt 2 ∧
      4 + 6 * Real.sqrt 2 ≠ (12.4852 : ℝ) ∧
      (coxeterGraph.distIndepNum 1 : ℝ) < 4 + 6 * Real.sqrt 2 ∧
      (coxeterGraph.distIndepNum 1 : ℝ) = 12 ∧
      coxeterGraph.shannonCapacity ≤ 4 + 6 * Real.sqrt 2 := by
  have htr := coxeterMinorPolyOne_spec.2.1
  have h12 := coxeterGraph_indepNum_one_and_hoffman.1
  have hsha := coxeterGraph_indepNum_one_and_hoffman.2.2.1
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hlt : (12.4852 : ℝ) < 4 + 6 * Real.sqrt 2 := by
    by_contra hle
    rw [not_lt] at hle
    nlinarith
  have hα_lt : (coxeterGraph.distIndepNum 1 : ℝ) < 4 + 6 * Real.sqrt 2 := by
    rw [h12]
    norm_num
    linarith
  have hα_eq : (coxeterGraph.distIndepNum 1 : ℝ) = 12 := by
    rw [h12]
    norm_num
  exact ⟨htr, hlt, hlt.ne', hα_lt, hα_eq, hsha⟩

end ErratumTableTwoK1

/-! ### 8. Shannon Polynomial Normalization on McLaughlin & Schläfli (`main.tex:819, 824`) -/

section ErratumShannonPolyNormalization

/-- **Erratum 8 (`main.tex:819, 824`)**:
1. On the McLaughlin first subconstituent `G_M = ellipticQuadricGraph (ZMod 3) 0 1`, the printed
   polynomial `s_M(x) = (28 : ℝ)⁻¹ * (x - 2)` has weighted spectral sum `-8 ≠ 1` and diagonal
   `-2 / 28 ≠ 1 / 112`, so `¬ IsShannonPolyFeasible G_M 1 I s_M` for every `I`.
2. On the Schläfli complement `G_S = ellipticQuadricGraph (ZMod 2) 1 1`, the unnormalized
   polynomial `s_S(x) = (20 : ℝ)⁻¹ * (1 - x)` has weighted spectral sum `27 / 20 ≠ 1` and
   diagonal `1 / 20 ≠ 1 / 27`, so `¬ IsShannonPolyFeasible G_S 1 I s_S` for every `I`. -/
theorem erratum_shannonPoly_schlafli_and_mclaughlin :
    let G_M := ellipticQuadricGraph (ZMod 3) 0 1
    let _ : DecidableEq (QuadricPoint (ZMod 3) 0 1) := Classical.decEq _
    let _ : DecidableRel G_M.Adj := Classical.decRel G_M.Adj
    let s_M : ℝ[X] := Polynomial.C ((28 : ℝ)⁻¹) * (Polynomial.X - Polynomial.C 2)
    let G_S := ellipticQuadricGraph (ZMod 2) 1 1
    let _ : DecidableEq (QuadricPoint (ZMod 2) 1 1) := Classical.decEq _
    let _ : DecidableRel G_S.Adj := Classical.decRel G_S.Adj
    let s_S : ℝ[X] := Polynomial.C ((20 : ℝ)⁻¹) * (1 - Polynomial.X)
    (∑ j : Fin (numDistinctEigenvalues G_M),
        (G_M.eigenvalueMultiplicity (distinctEigenvalues G_M j) : ℝ) *
          s_M.eval (distinctEigenvalues G_M j) = -8) ∧
      (-8 : ℝ) ≠ 1 ∧
      (∀ u, (Polynomial.aeval (G_M.adjMatrix ℝ) s_M) u u = -2 / 28) ∧
      (-2 / 28 : ℝ) ≠ 1 / 112 ∧
      (∀ I : Finset (Fin (numDistinctEigenvalues G_M)),
        ¬ IsShannonPolyFeasible G_M 1 I s_M) ∧
    (∑ j : Fin (numDistinctEigenvalues G_S),
        (G_S.eigenvalueMultiplicity (distinctEigenvalues G_S j) : ℝ) *
          s_S.eval (distinctEigenvalues G_S j) = 27 / 20) ∧
      (27 / 20 : ℝ) ≠ 1 ∧
      (∀ u, (Polynomial.aeval (G_S.adjMatrix ℝ) s_S) u u = 1 / 20) ∧
      (1 / 20 : ℝ) ≠ 1 / 27 ∧
      (∀ I : Finset (Fin (numDistinctEigenvalues G_S)),
        ¬ IsShannonPolyFeasible G_S 1 I s_S) := by
  intro G_M instEqM instAdjM s_M G_S instEqS instAdjS s_S
  obtain ⟨_, _, _, _, _, ⟨hnumM, he0M, he1M, he2M, _⟩, hm30, hm2, hm_10, _⟩ :=
    mclaughlinSubconstituent_haemers_vs_hoffman
  obtain ⟨_, _, _, _, _, ⟨hnumS, he0S, he1S, he2S, _⟩, hm10, hm1, hm_5, _⟩ :=
    schlafliComplement_haemers_vs_hoffman
  have hnumM' : numDistinctEigenvalues G_M = 3 := hnumM
  have hnumS' : numDistinctEigenvalues G_S = 3 := hnumS
  have hsumM : ∑ j : Fin (numDistinctEigenvalues G_M),
      (G_M.eigenvalueMultiplicity (distinctEigenvalues G_M j) : ℝ) *
        s_M.eval (distinctEigenvalues G_M j) = -8 := by
    have heq : (∑ j : Fin (numDistinctEigenvalues G_M),
          (G_M.eigenvalueMultiplicity (distinctEigenvalues G_M j) : ℝ) *
            s_M.eval (distinctEigenvalues G_M j)) =
        ∑ k : Fin 3,
          (G_M.eigenvalueMultiplicity (distinctEigenvalues G_M ⟨k.val, by omega⟩) : ℝ) *
            s_M.eval (distinctEigenvalues G_M ⟨k.val, by omega⟩) :=
      Fintype.sum_equiv (Fin.castOrderIso hnumM').toEquiv _ _ fun _ ↦ rfl
    rw [heq, Fin.sum_univ_three]
    change (G_M.eigenvalueMultiplicity (distinctEigenvalues G_M ⟨0, by omega⟩) : ℝ) *
          s_M.eval (distinctEigenvalues G_M ⟨0, by omega⟩) +
        (G_M.eigenvalueMultiplicity (distinctEigenvalues G_M ⟨1, by omega⟩) : ℝ) *
          s_M.eval (distinctEigenvalues G_M ⟨1, by omega⟩) +
        (G_M.eigenvalueMultiplicity (distinctEigenvalues G_M ⟨2, by omega⟩) : ℝ) *
          s_M.eval (distinctEigenvalues G_M ⟨2, by omega⟩) = -8
    have he0' : distinctEigenvalues G_M ⟨0, by omega⟩ = 30 := he0M
    have he1' : distinctEigenvalues G_M ⟨1, by omega⟩ = 2 := he1M
    have he2' : distinctEigenvalues G_M ⟨2, by omega⟩ = -10 := he2M
    rw [he0', he1', he2', hm30, hm2, hm_10]
    simp only [s_M, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  have hdiagM : ∀ u, (Polynomial.aeval (G_M.adjMatrix ℝ) s_M) u u = -2 / 28 := fun u ↦ by
    simp only [s_M, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply_eq, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl,
      ↓reduceIte, smul_eq_mul]
    norm_num
  have hnfeasM : ∀ I : Finset (Fin (numDistinctEigenvalues G_M)),
      ¬ IsShannonPolyFeasible G_M 1 I s_M := fun I hI ↦ by
    have h1 := ((isShannonPolyFeasible_def _ _ _ _).mp hI).2.2
    rw [hsumM] at h1
    norm_num at h1
  have hsumS : ∑ j : Fin (numDistinctEigenvalues G_S),
      (G_S.eigenvalueMultiplicity (distinctEigenvalues G_S j) : ℝ) *
        s_S.eval (distinctEigenvalues G_S j) = 27 / 20 := by
    have heq : (∑ j : Fin (numDistinctEigenvalues G_S),
          (G_S.eigenvalueMultiplicity (distinctEigenvalues G_S j) : ℝ) *
            s_S.eval (distinctEigenvalues G_S j)) =
        ∑ k : Fin 3,
          (G_S.eigenvalueMultiplicity (distinctEigenvalues G_S ⟨k.val, by omega⟩) : ℝ) *
            s_S.eval (distinctEigenvalues G_S ⟨k.val, by omega⟩) :=
      Fintype.sum_equiv (Fin.castOrderIso hnumS').toEquiv _ _ fun _ ↦ rfl
    rw [heq, Fin.sum_univ_three]
    change (G_S.eigenvalueMultiplicity (distinctEigenvalues G_S ⟨0, by omega⟩) : ℝ) *
          s_S.eval (distinctEigenvalues G_S ⟨0, by omega⟩) +
        (G_S.eigenvalueMultiplicity (distinctEigenvalues G_S ⟨1, by omega⟩) : ℝ) *
          s_S.eval (distinctEigenvalues G_S ⟨1, by omega⟩) +
        (G_S.eigenvalueMultiplicity (distinctEigenvalues G_S ⟨2, by omega⟩) : ℝ) *
          s_S.eval (distinctEigenvalues G_S ⟨2, by omega⟩) = 27 / 20
    have he0' : distinctEigenvalues G_S ⟨0, by omega⟩ = 10 := he0S
    have he1' : distinctEigenvalues G_S ⟨1, by omega⟩ = 1 := he1S
    have he2' : distinctEigenvalues G_S ⟨2, by omega⟩ = -5 := he2S
    rw [he0', he1', he2', hm10, hm1, hm_5]
    simp only [s_S, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  have hdiagS : ∀ u, (Polynomial.aeval (G_S.adjMatrix ℝ) s_S) u u = 1 / 20 := fun u ↦ by
    simp only [s_S, map_mul, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply_eq, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl,
      ↓reduceIte, smul_eq_mul]
    norm_num
  have hnfeasS : ∀ I : Finset (Fin (numDistinctEigenvalues G_S)),
      ¬ IsShannonPolyFeasible G_S 1 I s_S := fun I hI ↦ by
    have h1 := ((isShannonPolyFeasible_def _ _ _ _).mp hI).2.2
    rw [hsumS] at h1
    norm_num at h1
  exact ⟨hsumM, by norm_num, hdiagM, by norm_num, hnfeasM,
    hsumS, by norm_num, hdiagS, by norm_num, hnfeasS⟩

end ErratumShannonPolyNormalization

end Papers.arxiv_2510_16151
