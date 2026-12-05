module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Eng, Timothy Harris, Mike Krebs,
   Mason Meeks, Claudia Maria Schmidt, "Four plane unit vectors generate a $3$-colorable graph",
   arXiv:2511.10813, https://arxiv.org/abs/2511.10813. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SmallUnitDistance.Basic
public import PaperLib.Combinatorics.SmallUnitDistance.MoserSpindle
public import Papers.arxiv_2511_10813.MainTheorem

import PaperLib.Combinatorics.SimpleGraph.DistanceLayerColoring
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar Unit Vector Cayley Graphs, $\chi_{\max}(n)$, and Moser's Spindle

Formalization of Section 1 (`cor-main`, connected finite planar unit-distance subgraph embedding,
de Bruijn–Erdős stabilization $\chi(\mathbb{R}^2) = \chi_{\max}(n)$ for large $n$, and Moser
spindle bound $\chi_{\max}(7) \ge 4$) and Section 3 (proof that Theorem 1.2 implies Corollary 1.1)
for `arXiv:2511.10813` (*Four plane unit vectors generate a $3$-colorable graph*) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `chiMax_mono`: $m \le n \implies \chi_{\max}(m) \le \chi_{\max}(n)$.
* `unitVectorCayleyGraph_fin1_chromaticNumber`, `unitVectorCayleyGraph_fin2_chromaticNumber`:
  exact chromatic number $2$ for $n = 1$ and $n = 2$ plane unit vectors.
* `unitVectorCayleyGraph_fin3_colorable_three`, `unitVectorCayleyGraph_fin4_colorable_three`:
  $3$-colorability for $n = 3$ and $n = 4$ plane unit vectors.
* `cor_main`: Corollary 1.1 ($\chi_{\max}(1) = \chi_{\max}(2) = 2$ and
  $\chi_{\max}(3) = \chi_{\max}(4) = 3$).
* `connected_finite_unitDist_subgraph_unitVectorCayleyGraph`: every connected finite planar
  unit-distance graph embeds as a subgraph of `unitVectorCayleyGraph v`.
* `chromaticNumber_unitDistGraph_plane_eq_chiMax_of_large`: via the de Bruijn–Erdős compactness
  theorem, $\chi(\mathbb{R}^2) = \chi_{\max}(n)$ for all sufficiently large $n$.
* `four_le_chiMax_seven`: $\chi_{\max}(7) \ge 4$ via Moser's spindle (`moserSpindle`).
-/

public section

namespace Papers.arxiv_2511_10813

open Matrix SimpleGraph

/-! ### Heuberger Matrices for Planar Vector Tuples and Signed Permutations -/

private theorem fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> first
    | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))

private theorem linearIndependent_rat_of_int {m r : ℕ} (f : Fin r → Fin m → ℤ)
    (hf : LinearIndependent ℤ f) :
    LinearIndependent ℚ (fun j i ↦ (f j i : ℚ)) := by
  rw [linearIndependent_iff']
  intro s g hg j hj
  let d : ℕ := ∏ k ∈ s, (g k).den
  let c : Fin r → ℤ := fun k ↦ if k ∈ s then (g k).num * ((d / (g k).den : ℕ) : ℤ) else 0
  have hq : ∀ k ∈ s, (c k : ℚ) = (d : ℚ) * g k := by
    intro k hk
    have hdvd : (g k).den ∣ d := Finset.dvd_prod_of_mem _ hk
    have hden_ne : ((g k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g k).den_nz
    have hd_eq : (d : ℚ) = ((d / (g k).den : ℕ) : ℚ) * ((g k).den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    have hrat : g k * ((g k).den : ℚ) = ((g k).num : ℚ) := Rat.mul_den_eq_num (g k)
    apply mul_right_cancel₀ hden_ne
    simp only [c, hk, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
    calc
      ((g k).num : ℚ) * ((d / (g k).den : ℕ) : ℚ) * ((g k).den : ℚ)
          = ((g k).num : ℚ) * (((d / (g k).den : ℕ) : ℚ) * ((g k).den : ℚ)) := by ring
      _ = ((g k).num : ℚ) * (d : ℚ) := by rw [← hd_eq]
      _ = (g k * ((g k).den : ℚ)) * (d : ℚ) := by rw [hrat]
      _ = (d : ℚ) * g k * ((g k).den : ℚ) := by ring
  have hsum0 : (∑ k ∈ s, c k • f k) = 0 := by
    ext i
    have h1 : (∑ k ∈ s, (c k : ℚ) * (f k i : ℚ)) = 0 := by
      calc
        ∑ k ∈ s, (c k : ℚ) * (f k i : ℚ)
            = ∑ k ∈ s, ((d : ℚ) * g k) * (f k i : ℚ) :=
              Finset.sum_congr rfl fun k hk ↦ by rw [hq k hk]
        _ = (d : ℚ) * ∑ k ∈ s, g k * (f k i : ℚ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (d : ℚ) * 0 := by congr 1; simpa using congrFun hg i
        _ = 0 := mul_zero _
    have h1Z : (∑ k ∈ s, c k * f k i : ℤ) = 0 := by
      exact_mod_cast (by simpa using h1 : ((∑ k ∈ s, c k * f k i : ℤ) : ℚ) = 0)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1Z
  have hcj : c j = 0 := (linearIndependent_iff'.mp hf) s c hsum0 j hj
  simp only [c, hj, ↓reduceIte, mul_eq_zero] at hcj
  rcases hcj with hnum | hdiv
  · exact Rat.num_eq_zero.mp hnum
  · have hdvd : (g j).den ∣ d := Finset.dvd_prod_of_mem _ hj
    have hpos : 0 < d / (g j).den := Nat.div_pos (Nat.le_of_dvd (Finset.prod_pos fun k _ ↦
      (g k).pos) hdvd) (g j).pos
    omega

private theorem exists_fullRank_heubergerMatrix {m : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin 2)) :
    ∃ (r : ℕ) (M : Matrix (Fin m) (Fin r) ℤ),
      r ≤ m ∧
      heubergerSubgroup M = AddMonoidHom.ker (tupleEvalHom v) ∧
      Matrix.rank (M.map (Int.castRingHom ℚ)) = r := by
  let K : Submodule ℤ (Fin m → ℤ) :=
    AddSubgroup.toIntSubmodule (AddMonoidHom.ker (tupleEvalHom v))
  obtain ⟨r, snf⟩ := Submodule.smithNormalForm (Pi.basisFun ℤ (Fin m)) K
  let M : Matrix (Fin m) (Fin r) ℤ := Matrix.of fun i j ↦ (snf.bN j : Fin m → ℤ) i
  have hr_le : r ≤ m := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective snf.f snf.f.injective
  have hsub : heubergerSubgroup M = AddMonoidHom.ker (tupleEvalHom v) := by
    ext y
    simp only [mem_heubergerSubgroup_iff, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨u, rfl⟩
      have hy : (∑ j : Fin r, u j • (snf.bN j : Fin m → ℤ)) ∈ K :=
        Submodule.sum_mem K fun j _ ↦ K.smul_mem (u j) (snf.bN j).2
      have hval : (∑ j : Fin r, u j • (snf.bN j : Fin m → ℤ)) = M *ᵥ u := by
        ext i; simp [M, Matrix.mulVec, dotProduct, mul_comm]
      rw [hval] at hy
      exact hy
    · intro hy
      refine ⟨fun j ↦ snf.bN.repr ⟨y, hy⟩ j, ?_⟩
      ext i
      have hrep := congrArg Subtype.val (snf.bN.sum_repr ⟨y, hy⟩)
      rw [Submodule.coe_sum] at hrep
      have hi := congrFun hrep i
      simp only [Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at hi
      simpa [M, Matrix.mulVec, dotProduct, mul_comm] using hi
  have hli : LinearIndependent ℚ (Matrix.col (M.map (Int.castRingHom ℚ))) := by
    have hliZ : LinearIndependent ℤ (fun j : Fin r ↦ (snf.bN j : Fin m → ℤ)) :=
      snf.bN.linearIndependent.map' K.subtype (Submodule.ker_subtype K)
    have hcol : Matrix.col (M.map (Int.castRingHom ℚ)) =
        fun (j : Fin r) (i : Fin m) ↦ ((snf.bN j : Fin m → ℤ) i : ℚ) := by
      ext j i; rfl
    rw [hcol]
    exact linearIndependent_rat_of_int _ hliZ
  have hrank : Matrix.rank (M.map (Int.castRingHom ℚ)) = r := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨r, M, hr_le, hsub, hrank⟩

private noncomputable def unitVectorIsoSacg {m r : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin 2)) (M : Matrix (Fin m) (Fin r) ℤ)
    (hsub : heubergerSubgroup M = AddMonoidHom.ker (tupleEvalHom v)) :
    unitVectorCayleyGraph v ≃g sacgGraph M :=
  let vSub : Fin m → unitVectorGroup v :=
    fun i ↦ ⟨v i, AddSubgroup.subset_closure ⟨i, rfl⟩⟩
  have hcoe : ∀ a : Fin m → ℤ,
      ((tupleEvalHom vSub a : unitVectorGroup v) : EuclideanSpace ℝ (Fin 2)) =
        tupleEvalHom v a := by
    intro a
    change (unitVectorGroup v).subtype (tupleEvalHom vSub a) = tupleEvalHom v a
    simp only [tupleEvalHom_apply, map_sum, map_zsmul]
    rfl
  have hsurj : Function.Surjective (tupleEvalHom vSub) := by
    rintro ⟨x, hx⟩
    change x ∈ AddSubgroup.closure (Set.range v) at hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      exact ⟨Pi.single i 1, by simp [vSub]⟩
    | zero => exact ⟨0, Subtype.ext (by simp)⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨a, ha⟩; rcases hy with ⟨b, hb⟩
      refine ⟨a + b, Subtype.ext ?_⟩
      rw [map_add, AddSubgroup.coe_add, congrArg Subtype.val ha, congrArg Subtype.val hb]
    | neg x _ hx =>
      rcases hx with ⟨a, ha⟩
      refine ⟨-a, Subtype.ext ?_⟩
      rw [map_neg, NegMemClass.coe_neg, congrArg Subtype.val ha]
  have hker : IsHeubergerMatrix vSub M := by
    rw [isHeubergerMatrix_iff]
    intro a
    have ha : a ∈ heubergerSubgroup M ↔ a ∈ AddMonoidHom.ker (tupleEvalHom v) := by rw [hsub]
    simpa [mem_heubergerSubgroup_iff, AddMonoidHom.mem_ker, ← hcoe a,
      Subtype.ext_iff, tupleEvalHom_apply] using ha
  let e₀ := cayleyIsoSacgGraph vSub M hsurj hker
  have hgr : unitVectorCayleyGraph v =
      SimpleGraph.addCayley {g : unitVectorGroup v | ∃ i : Fin m, g = vSub i ∨ g = -vSub i} := by
    rw [unitVectorCayleyGraph_def]
    congr 1; ext g
    simp only [Set.mem_ofPred_eq, Subtype.ext_iff, NegMemClass.coe_neg]
    rfl
  { toEquiv := e₀.toEquiv
    map_rel_iff' := fun {x y} ↦ by rw [hgr]; exact e₀.map_rel_iff' }

private def unitVectorCayleyGraphIsoOfGenPM {m n : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin 2)) (w : Fin n → EuclideanSpace ℝ (Fin 2))
    (hvw : ∀ i : Fin m, ∃ j : Fin n, v i = w j ∨ v i = -w j)
    (hwv : ∀ j : Fin n, ∃ i : Fin m, w j = v i ∨ w j = -v i) :
    unitVectorCayleyGraph v ≃g unitVectorCayleyGraph w :=
  have hgrp : unitVectorGroup v = unitVectorGroup w := by
    apply le_antisymm
    · rw [unitVectorGroup_def, unitVectorGroup_def, AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨j, hj | hj⟩ := hvw i
      · rw [hj]; exact AddSubgroup.subset_closure ⟨j, rfl⟩
      · rw [hj]; exact (unitVectorGroup w).neg_mem (AddSubgroup.subset_closure ⟨j, rfl⟩)
    · rw [unitVectorGroup_def, unitVectorGroup_def, AddSubgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨i, hi | hi⟩ := hwv j
      · rw [hi]; exact AddSubgroup.subset_closure ⟨i, rfl⟩
      · rw [hi]; exact (unitVectorGroup v).neg_mem (AddSubgroup.subset_closure ⟨i, rfl⟩)
  let eGrp : unitVectorGroup v ≃+ unitVectorGroup w :=
    { toFun := fun x ↦ ⟨x.1, hgrp ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, hgrp.symm ▸ y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }
  { toEquiv := eGrp.toEquiv
    map_rel_iff' := fun {x y} ↦ by
      rw [unitVectorCayleyGraph_adj_iff, unitVectorCayleyGraph_adj_iff]
      refine and_congr eGrp.injective.ne_iff ?_
      have hcoe : ∀ z : unitVectorGroup v,
          ((eGrp.toEquiv z : unitVectorGroup w) : EuclideanSpace ℝ (Fin 2)) =
            (z : EuclideanSpace ℝ (Fin 2)) := fun _ ↦ rfl
      rw [hcoe x, hcoe y]
      constructor
      · rintro ⟨j, hj | hj⟩
        · obtain ⟨i, hi | hi⟩ := hwv j
          · exact ⟨i, Or.inl (hj.trans hi)⟩
          · exact ⟨i, Or.inr (hj.trans hi)⟩
        · obtain ⟨i, hi | hi⟩ := hwv j
          · exact ⟨i, Or.inr (hj.trans (by rw [hi]))⟩
          · exact ⟨i, Or.inl (hj.trans (by rw [hi, neg_neg]))⟩
      · rintro ⟨i, hi | hi⟩
        · obtain ⟨j, hj | hj⟩ := hvw i
          · exact ⟨j, Or.inl (hi.trans hj)⟩
          · exact ⟨j, Or.inr (hi.trans hj)⟩
        · obtain ⟨j, hj | hj⟩ := hvw i
          · exact ⟨j, Or.inr (hi.trans (by rw [hj]))⟩
          · exact ⟨j, Or.inl (hi.trans (by rw [hj, neg_neg]))⟩ }

private theorem not_hasLoops_of_unit {m r : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin 2)) (hv : ∀ i : Fin m, ‖v i‖ = 1)
    (M : Matrix (Fin m) (Fin r) ℤ)
    (hsub : heubergerSubgroup M = AddMonoidHom.ker (tupleEvalHom v)) :
    ¬ HasLoops M := by
  rintro ⟨i, hi⟩
  rw [hsub, AddMonoidHom.mem_ker, tupleEvalHom_single, one_smul] at hi
  have h0 : ‖v i‖ = 0 := by rw [hi, norm_zero]
  linarith [hv i]

private theorem unitVectorGroup_infinite {m : ℕ} (hm : 0 < m)
    (v : Fin m → EuclideanSpace ℝ (Fin 2)) (hv : ∀ i : Fin m, ‖v i‖ = 1) :
    Infinite (unitVectorGroup v) := by
  let i₀ : Fin m := ⟨0, hm⟩
  let g₀ : unitVectorGroup v := ⟨v i₀, AddSubgroup.subset_closure ⟨i₀, rfl⟩⟩
  refine Infinite.of_injective (fun k : ℤ ↦ k • g₀) fun a b hab ↦ ?_
  have hcoe : (a : ℝ) • v i₀ = (b : ℝ) • v i₀ := by
    have := congrArg Subtype.val hab
    simpa [g₀, Int.cast_smul_eq_zsmul ℝ] using this
  have hdiff : ((a - b : ℤ) : ℝ) • v i₀ = 0 := by
    push_cast; rw [sub_smul, hcoe, sub_self]
  have hnorm : |((a - b : ℤ) : ℝ)| = 0 := by
    have h0 := congrArg norm hdiff
    rw [norm_smul, Real.norm_eq_abs, hv i₀, mul_one, norm_zero] at h0
    exact h0
  have : ((a - b : ℤ) : ℝ) = 0 := abs_eq_zero.mp hnorm
  have : a - b = 0 := by exact_mod_cast this
  linarith

private theorem signedPerm_unitVector_equiv {m r : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin 2)) (hv : ∀ i : Fin m, ‖v i‖ = 1)
    (M : Matrix (Fin m) (Fin r) ℤ)
    (hsub : heubergerSubgroup M = AddMonoidHom.ker (tupleEvalHom v))
    {P : Matrix (Fin m) (Fin m) ℤ} {U : Matrix (Fin r) (Fin r) ℤ}
    (hP : IsSignedPermMatrix P) (hU : IsUnimodular U) :
    ∃ (w : Fin m → EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin m, ‖w i‖ = 1) ∧
      heubergerSubgroup (P * M * U) = AddMonoidHom.ker (tupleEvalHom w) ∧
      Nonempty (unitVectorCayleyGraph w ≃g unitVectorCayleyGraph v) := by
  rcases (isSignedPermMatrix_iff P).mp hP with ⟨σ, ε, hε, rfl⟩
  let w : Fin m → EuclideanSpace ℝ (Fin 2) := fun i ↦ ε i • v (σ i)
  have hw_norm : ∀ i : Fin m, ‖w i‖ = 1 := fun i ↦ by
    dsimp [w]
    rcases hε i with h1 | h1
    · rw [h1, one_smul, hv]
    · rw [h1, neg_one_smul, norm_neg, hv]
  have heval : ∀ a : Fin m → ℤ,
      tupleEvalHom w a =
        tupleEvalHom v ((Matrix.of fun r c ↦ if c = σ r then ε r else 0)ᵀ *ᵥ a) := fun a ↦ by
    simp only [tupleEvalHom_apply, w]
    calc
      ∑ i : Fin m, a i • (ε i • v (σ i))
          = ∑ i : Fin m, (ε i * a i) • v (σ i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul, mul_comm]
      _ = ∑ k : Fin m, (ε (σ.symm k) * a (σ.symm k)) • v k :=
            Fintype.sum_equiv σ (fun i ↦ (ε i * a i) • v (σ i))
              (fun k ↦ (ε (σ.symm k) * a (σ.symm k)) • v k) fun i ↦ by simp
      _ = ∑ k : Fin m, ((Matrix.of fun r c ↦ if c = σ r then ε r else 0)ᵀ *ᵥ a) k • v k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            congr 1
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
            rw [Finset.sum_eq_single (σ.symm k)]
            · simp
            · intro i _ hi
              have hk : k ≠ σ i := fun h ↦ hi (by rw [h, Equiv.symm_apply_apply])
              simp [hk]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hsub' : heubergerSubgroup (Matrix.of (fun r c ↦ if c = σ r then ε r else 0) * M * U) =
      AddMonoidHom.ker (tupleEvalHom w) := by
    rw [heubergerSubgroup_mul_unimodular _ hU]
    ext a
    simp only [mem_heubergerSubgroup_iff, AddMonoidHom.mem_ker, heval]
    let Q := Matrix.of fun r c ↦ if c = σ r then ε r else 0
    have hQ : IsSignedPermMatrix Q := ⟨σ, ε, hε, rfl⟩
    constructor
    · rintro ⟨u, rfl⟩
      change (tupleEvalHom v) (Qᵀ *ᵥ ((Q * M) *ᵥ u)) = 0
      rw [← AddMonoidHom.mem_ker, ← hsub, mem_heubergerSubgroup_iff]
      refine ⟨u, ?_⟩
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc Qᵀ Q M, hQ.transpose_mul_self, Matrix.one_mul]
    · intro ha
      rw [← AddMonoidHom.mem_ker, ← hsub, mem_heubergerSubgroup_iff] at ha
      rcases ha with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      change (Q * M) *ᵥ u = a
      rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_mulVec,
        hQ.mul_transpose_self, Matrix.one_mulVec]
  have hiso : unitVectorCayleyGraph w ≃g unitVectorCayleyGraph v :=
    unitVectorCayleyGraphIsoOfGenPM w v
      (fun i ↦ ⟨σ i, by
        dsimp [w]
        rcases hε i with h1 | h1
        · exact Or.inl (by simp [h1])
        · exact Or.inr (by simp [h1])⟩)
      (fun k ↦ ⟨σ.symm k, by
        dsimp [w]
        rcases hε (σ.symm k) with h1 | h1
        · exact Or.inl (by simp [h1])
        · exact Or.inr (by simp [h1])⟩)
  exact ⟨w, hw_norm, hsub', ⟨hiso⟩⟩

private theorem rank_eq_card_sacg_finite_absurd {m r : ℕ} (hm : 0 < m)
    (v : Fin m → EuclideanSpace ℝ (Fin 2)) (hv : ∀ i : Fin m, ‖v i‖ = 1)
    (M : Matrix (Fin m) (Fin r) ℤ)
    (hsub : heubergerSubgroup M = AddMonoidHom.ker (tupleEvalHom v))
    (hrank : Matrix.rank (M.map (Int.castRingHom ℚ)) = r) (hmr : m = r) : False := by
  subst hmr
  have hfin : Finite (sacgGroup M) := (sacgGroup_finite_iff M hrank).mpr rfl
  let e := unitVectorIsoSacg v M hsub
  have hfin_u : Finite (unitVectorGroup v) := Finite.of_equiv (sacgGroup M) e.symm.toEquiv
  have : Infinite (unitVectorGroup v) := unitVectorGroup_infinite hm v hv
  exact not_finite (unitVectorGroup v)

/-! ### Monotonicity and Exact Bounds for $n = 1, 2, 3, 4$ -/

/-- $\chi_{\max}$ is nondecreasing: $m \le n \implies \chi_{\max}(m) \le \chi_{\max}(n)$. -/
theorem chiMax_mono {m n : ℕ} (hmn : m ≤ n) : chiMax m ≤ chiMax n := by
  rw [chiMax_def, chiMax_def]
  refine sSup_le ?_
  rintro c ⟨v, hv, rfl⟩
  by_cases hm : m = 0
  · subst hm
    have hbot : unitVectorCayleyGraph v = ⊥ := by
      ext x y
      rw [unitVectorCayleyGraph_adj_iff]
      simp only [SimpleGraph.bot_adj, iff_false, not_and, not_exists]
      intro _ i; exact Fin.elim0 i
    have hchi1 : (unitVectorCayleyGraph v).chromaticNumber = 1 := by
      have : Nonempty (unitVectorGroup v) := ⟨0⟩
      rw [hbot]
      exact SimpleGraph.chromaticNumber_bot
    by_cases hn : n = 0
    · subst hn
      exact le_csSup (OrderTop.bddAbove _) ⟨v, hv, rfl⟩
    · let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have he0 : ‖e0‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        norm_num [e0]
      let w : Fin n → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e0
      have h2le : (2 : ℕ∞) ≤ (unitVectorCayleyGraph w).chromaticNumber := by
        let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        let g₀ : unitVectorGroup w := ⟨w i₀, AddSubgroup.subset_closure ⟨i₀, rfl⟩⟩
        have hadj : (unitVectorCayleyGraph w).Adj 0 g₀ := by
          rw [unitVectorCayleyGraph_adj_iff]
          refine ⟨fun h0 ↦ ?_, i₀, Or.inl (by simp [g₀])⟩
          have hnorm : ‖w i₀‖ = 0 := by
            have := congrArg Subtype.val h0.symm
            simpa [g₀] using congrArg norm this
          linarith [he0]
        exact SimpleGraph.two_le_chromaticNumber_of_adj hadj
      rw [hchi1]
      exact (show (1 : ℕ∞) ≤ 2 by norm_num).trans
        (h2le.trans (le_csSup (OrderTop.bddAbove _) ⟨w, fun _ ↦ he0, rfl⟩))
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let w : Fin n → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ if hj : j.1 < m then v ⟨j.1, hj⟩ else v ⟨0, hm_pos⟩
    have hw : ∀ j : Fin n, ‖w j‖ = 1 := fun j ↦ by
      dsimp [w]; split_ifs <;> exact hv _
    have hiso : unitVectorCayleyGraph v ≃g unitVectorCayleyGraph w :=
      unitVectorCayleyGraphIsoOfGenPM v w
        (fun i ↦ ⟨⟨i.1, lt_of_lt_of_le i.isLt hmn⟩,
          Or.inl (by dsimp [w]; simp [i.isLt])⟩)
        (fun j ↦ by
          dsimp [w]
          split_ifs with hjlt
          · exact ⟨⟨j.1, hjlt⟩, Or.inl rfl⟩
          · exact ⟨⟨0, hm_pos⟩, Or.inl rfl⟩)
    have hchi_eq : (unitVectorCayleyGraph v).chromaticNumber =
        (unitVectorCayleyGraph w).chromaticNumber :=
      le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom hiso.toHom)
        (SimpleGraph.chromaticNumber_mono_of_hom hiso.symm.toHom)
    rw [hchi_eq]
    exact le_csSup (OrderTop.bddAbove _) ⟨w, hw, rfl⟩

/-- Any $1$-tuple of plane unit vectors generates a Cayley graph of chromatic number $2$. -/
theorem unitVectorCayleyGraph_fin1_chromaticNumber
    (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (hv : ∀ i : Fin 1, ‖v i‖ = 1) :
    (unitVectorCayleyGraph v).chromaticNumber = 2 := by
  obtain ⟨r, M, hr_le, hsub, hrank⟩ := exists_fullRank_heubergerMatrix v
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hr1 : r = 1 := by omega
    subst hr1
    exact rank_eq_card_sacg_finite_absurd (by decide) v hv M hsub hrank rfl
  subst hr0
  have hnoloop := not_hasLoops_of_unit v hv M hsub
  have he := unitVectorIsoSacg v M hsub
  have hchi_eq : (unitVectorCayleyGraph v).chromaticNumber = (sacgGraph M).chromaticNumber :=
    le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom he.toHom)
      (SimpleGraph.chromaticNumber_mono_of_hom he.symm.toHom)
  rw [hchi_eq, chromaticNumber_eq_two_iff_even_colSum (by decide) M hnoloop]
  intro j
  exact Fin.elim0 j

/-- Any $2$-tuple of plane unit vectors generates a Cayley graph of chromatic number $2$. -/
theorem unitVectorCayleyGraph_fin2_chromaticNumber
    (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) (hv : ∀ i : Fin 2, ‖v i‖ = 1) :
    (unitVectorCayleyGraph v).chromaticNumber = 2 := by
  obtain ⟨r, M, hr_le, hsub, hrank⟩ := exists_fullRank_heubergerMatrix v
  have hnoloop := not_hasLoops_of_unit v hv M hsub
  have he := unitVectorIsoSacg v M hsub
  have hchi_eq : (unitVectorCayleyGraph v).chromaticNumber = (sacgGraph M).chromaticNumber :=
    le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom he.toHom)
      (SimpleGraph.chromaticNumber_mono_of_hom he.symm.toHom)
  rw [hchi_eq]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · exact (chromaticNumber_eq_two_iff_even_colSum (by decide) M hnoloop).mpr fun j ↦ Fin.elim0 j
  · have hcol : M 0 0 • v 0 + M 1 0 • v 1 = 0 := by
      have hm : M *ᵥ Pi.single 0 1 ∈ heubergerSubgroup M := ⟨Pi.single 0 1, rfl⟩
      rw [hsub, AddMonoidHom.mem_ker, tupleEvalHom_apply, Fin.sum_univ_two] at hm
      simpa [Matrix.mulVec, dotProduct] using hm
    have heq_norm : |(M 0 0 : ℝ)| = |(M 1 0 : ℝ)| := by
      have h0 : (M 0 0 : ℝ) • v 0 = -((M 1 0 : ℝ) • v 1) := by
        rw [eq_neg_iff_add_eq_zero, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
        exact hcol
      have hn := congrArg norm h0
      rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hv 0, hv 1,
        mul_one, mul_one] at hn
      exact hn
    have hpm : M 0 0 = M 1 0 ∨ M 0 0 = -M 1 0 := by
      have habs : |M 0 0| = |M 1 0| := by exact_mod_cast heq_norm
      exact abs_eq_abs.mp habs
    have heven : Even (∑ i : Fin 2, M i 0) := by
      rw [Fin.sum_univ_two]
      rcases hpm with h | h <;> rw [h]
      · exact ⟨M 1 0, by ring⟩
      · simp
    exact tomato_cage_even (by decide) M hnoloop heven
  · exact False.elim (rank_eq_card_sacg_finite_absurd (by decide) v hv M hsub hrank rfl)

private theorem equilateral_inner_neg_half (x y : EuclideanSpace ℝ (Fin 2))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ‖x + y‖ = 1) :
    inner ℝ x y = -1 / 2 := by
  have hsq : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_add_sq_real x y
  rw [hx, hy, hxy] at hsq
  linarith

private theorem zcombo_equilateral_norm_sq (x y : EuclideanSpace ℝ (Fin 2))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hinn : inner ℝ x y = -1 / 2) (p q : ℤ) :
    ‖p • x + q • y‖ ^ 2 = ((p ^ 2 - p * q + q ^ 2 : ℤ) : ℝ) := by
  rw [← Int.cast_smul_eq_zsmul ℝ p x, ← Int.cast_smul_eq_zsmul ℝ q y, norm_add_sq_real,
    norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, hx, hy, hinn]
  push_cast
  simp only [mul_one, sq_abs]
  ring

private theorem triangular_triple_colorable_three (w : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hw : ∀ i : Fin 3, ‖w i‖ = 1) (hsum : w 0 + w 1 + w 2 = 0) :
    (unitVectorCayleyGraph w).Colorable 3 := by
  have hxy : ‖w 0 + w 1‖ = 1 := by
    have h : w 0 + w 1 = -w 2 := eq_neg_of_add_eq_zero_left hsum
    rw [h, norm_neg, hw 2]
  have hinn : inner ℝ (w 0) (w 1) = -1 / 2 :=
    equilateral_inner_neg_half (w 0) (w 1) (hw 0) (hw 1) hxy
  let M : Matrix (Fin 3) (Fin 1) ℤ := Matrix.of ![![1], ![1], ![1]]
  have hsub : heubergerSubgroup M = AddMonoidHom.ker (tupleEvalHom w) := by
    ext c
    simp only [mem_heubergerSubgroup_iff, AddMonoidHom.mem_ker, tupleEvalHom_apply,
      Fin.sum_univ_three]
    constructor
    · rintro ⟨u, rfl⟩
      have h0 : (M *ᵥ u) 0 = u 0 := by simp [M, Matrix.mulVec, dotProduct]
      have h1 : (M *ᵥ u) 1 = u 0 := by simp [M, Matrix.mulVec, dotProduct]
      have h2 : (M *ᵥ u) 2 = u 0 := by simp [M, Matrix.mulVec, dotProduct]
      rw [h0, h1, h2, ← smul_add, ← smul_add, hsum, smul_zero]
    · intro hc
      have h2 : c 2 • w 2 = c 2 • (-(w 0 + w 1)) := by
        congr 1; exact eq_neg_of_add_eq_zero_left (by rw [← hsum]; abel)
      have hcomb : (c 0 - c 2) • w 0 + (c 1 - c 2) • w 1 = 0 := by
        rw [sub_smul, sub_smul]
        calc
          c 0 • w 0 - c 2 • w 0 + (c 1 • w 1 - c 2 • w 1)
              = c 0 • w 0 + c 1 • w 1 + -(c 2 • (w 0 + w 1)) := by rw [smul_add]; abel
          _ = c 0 • w 0 + c 1 • w 1 + c 2 • w 2 := by rw [h2, smul_neg]
          _ = 0 := hc
      have hsq :
          (((c 0 - c 2) ^ 2 - (c 0 - c 2) * (c 1 - c 2) + (c 1 - c 2) ^ 2 : ℤ) : ℝ) = 0 := by
        rw [← zcombo_equilateral_norm_sq (w 0) (w 1) (hw 0) (hw 1) hinn, hcomb, norm_zero]
        norm_num
      have hsqZ : (c 0 - c 2) ^ 2 - (c 0 - c 2) * (c 1 - c 2) + (c 1 - c 2) ^ 2 = 0 := by
        exact_mod_cast hsq
      have hdouble : (c 0 - c 1) ^ 2 + (c 0 - c 2) ^ 2 + (c 1 - c 2) ^ 2 = 0 := by
        linarith
      have hc02 : c 0 = c 2 := by nlinarith
      have hc12 : c 1 = c 2 := by nlinarith
      refine ⟨![c 2], ?_⟩
      ext i
      fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, hc02, hc12]
  have hnoloop := not_hasLoops_of_unit w hw M hsub
  have he := unitVectorIsoSacg w M hsub
  have hcol3 : (sacgGraph M).Colorable 3 :=
    colorable_three_of_zmod_hom M ![1, 1, 1] (fun i ↦ by fin_cases i <;> decide) fun j ↦ by
      have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
      rw [Fin.sum_univ_three]; decide
  exact hcol3.of_hom he.toHom

private theorem unitVectorCayleyGraph_drop_pm {m : ℕ}
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hdpm : ∃ i : Fin m, v (Fin.last m) = v i.castSucc ∨ v (Fin.last m) = -v i.castSucc) :
    Nonempty (unitVectorCayleyGraph v ≃g unitVectorCayleyGraph (fun i : Fin m ↦ v i.castSucc)) :=
  ⟨unitVectorCayleyGraphIsoOfGenPM v (fun i : Fin m ↦ v i.castSucc)
    (fun j ↦ by
      cases j using Fin.lastCases with
      | last => exact hdpm
      | cast i => exact ⟨i, Or.inl rfl⟩)
    (fun i ↦ ⟨i.castSucc, Or.inl rfl⟩)⟩

private theorem unitVector_dep_pm {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0)
    (hrel : a • x + b • y = 0) : y = x ∨ y = -x := by
  have hab : |a| = |b| := by
    have h0 : (a : ℝ) • x = -((b : ℝ) • y) := by
      rw [eq_neg_iff_add_eq_zero, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
      exact hrel
    have hn := congrArg norm h0
    rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hx, hy,
      mul_one, mul_one] at hn
    exact_mod_cast hn
  have ha0 : a ≠ 0 := by
    rcases hne with h | h
    · exact h
    · rw [← abs_ne_zero, hab, abs_ne_zero]; exact h
  rcases abs_eq_abs.mp hab.symm with hba | hba
  · rw [hba] at hrel
    have hadd : (a : ℝ) • (x + y) = 0 := by
      rw [smul_add, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
      exact hrel
    have hxy : x + y = 0 := (smul_eq_zero.mp hadd).resolve_left (Int.cast_ne_zero.mpr ha0)
    exact Or.inr (eq_neg_of_add_eq_zero_right hxy)
  · rw [hba] at hrel
    have hsub : (a : ℝ) • (x - y) = 0 := by
      rw [smul_sub, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, sub_eq_add_neg, ← neg_smul]
      exact hrel
    have hxy : x - y = 0 := (smul_eq_zero.mp hsub).resolve_left (Int.cast_ne_zero.mpr ha0)
    exact Or.inl (sub_eq_zero.mp hxy).symm

/-- Any $3$-tuple of plane unit vectors generates a $3$-colorable Cayley graph. -/
theorem unitVectorCayleyGraph_fin3_colorable_three
    (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (hv : ∀ i : Fin 3, ‖v i‖ = 1) :
    (unitVectorCayleyGraph v).Colorable 3 := by
  obtain ⟨r, M, hr_le, hsub, hrank⟩ := exists_fullRank_heubergerMatrix v
  have hnoloop := not_hasLoops_of_unit v hv M hsub
  have he := unitVectorIsoSacg v M hsub
  refine SimpleGraph.Colorable.of_hom he.toHom ?_
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · have hchi : (sacgGraph M).chromaticNumber = 2 :=
      (chromaticNumber_eq_two_iff_even_colSum (by decide) M hnoloop).mpr fun j ↦ Fin.elim0 j
    exact SimpleGraph.chromaticNumber_le_iff_colorable.mp (by rw [hchi]; norm_num)
  · exact SimpleGraph.chromaticNumber_le_iff_colorable.mp <| by
      rcases Int.even_or_odd (∑ i : Fin 3, M i 0) with hev | hod
      · rw [tomato_cage_even (by decide) M hnoloop hev]; norm_num
      · rw [tomato_cage_odd M hnoloop hod]; norm_num
  · obtain ⟨U, hU, hlt⟩ := exists_unimodular_lowerTriangular (by decide : 2 ≤ 3) M
    have h01 : (M * U) 0 1 = 0 := hlt 0 1 (by decide)
    have hsub' : heubergerSubgroup (M * U) = AddMonoidHom.ker (tupleEvalHom v) := by
      rw [heubergerSubgroup_mul_unimodular M hU, hsub]
    have hcol1_nz : (M * U) 1 1 ≠ 0 ∨ (M * U) 2 1 ≠ 0 := by
      by_contra! hzero
      have hcol : Matrix.col ((M * U).map (Int.castRingHom ℚ)) 1 = 0 := by
        ext i; fin_cases i <;> simp [h01, hzero.1, hzero.2]
      have hrk1 : Matrix.rank ((M * U).map (Int.castRingHom ℚ)) ≤ 1 := by
        rw [Matrix.rank_eq_finrank_span_cols]
        have hsp : Submodule.span ℚ (Set.range ((M * U).map (Int.castRingHom ℚ)).col) ≤
            Submodule.span ℚ {Matrix.col ((M * U).map (Int.castRingHom ℚ)) 0} := by
          rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
          rcases fin2_cases j with rfl | rfl
          · exact Submodule.subset_span rfl
          · rw [hcol]; exact Submodule.zero_mem _
        exact (Submodule.finrank_mono hsp).trans
          ((finrank_span_le_card _).trans (by rw [Set.toFinset_singleton, Finset.card_singleton]))
      have hdet : Matrix.rank ((M * U).map (Int.castRingHom ℚ)) = 2 := by
        obtain ⟨V, hUV, _⟩ := hU.exists_inv
        refine le_antisymm (Matrix.rank_le_width _) ?_
        calc
          2 = Matrix.rank (M.map (Int.castRingHom ℚ)) := hrank.symm
          _ = Matrix.rank (((M * U) * V).map (Int.castRingHom ℚ)) := by
                rw [Matrix.mul_assoc, hUV, Matrix.mul_one]
          _ ≤ Matrix.rank ((M * U).map (Int.castRingHom ℚ)) := by
                rw [Matrix.map_mul]; exact Matrix.rank_mul_le_left _ _
      omega
    have hrel : (M * U) 1 1 • v 1 + (M * U) 2 1 • v 2 = 0 := by
      have hm : (M * U) *ᵥ Pi.single 1 1 ∈ heubergerSubgroup (M * U) := ⟨Pi.single 1 1, rfl⟩
      rw [hsub', AddMonoidHom.mem_ker, tupleEvalHom_apply, Fin.sum_univ_three] at hm
      simpa [Matrix.mulVec, dotProduct, h01] using hm
    have hv12 := unitVector_dep_pm (hv 1) (hv 2) hcol1_nz hrel
    obtain ⟨edrop⟩ := unitVectorCayleyGraph_drop_pm v ⟨1, hv12⟩
    have hchi2 : (unitVectorCayleyGraph (fun i : Fin 2 ↦ v i.castSucc)).chromaticNumber = 2 :=
      unitVectorCayleyGraph_fin2_chromaticNumber _ fun i ↦ hv i.castSucc
    have hcol_v : (unitVectorCayleyGraph v).Colorable 3 :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp <| by
        rw [le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom edrop.toHom)
          (SimpleGraph.chromaticNumber_mono_of_hom edrop.symm.toHom), hchi2]
        norm_num
    exact hcol_v.of_hom he.symm.toHom
  · exact False.elim (rank_eq_card_sacg_finite_absurd (by decide) v hv M hsub hrank rfl)

/-- Any $4$-tuple of plane unit vectors generates a $3$-colorable Cayley graph (`Theorem 1.2`
application in `Section 3`). -/
theorem unitVectorCayleyGraph_fin4_colorable_three
    (v : Fin 4 → EuclideanSpace ℝ (Fin 2)) (hv : ∀ i : Fin 4, ‖v i‖ = 1) :
    (unitVectorCayleyGraph v).Colorable 3 := by
  obtain ⟨r, M, hr_le, hsub, hrank⟩ := exists_fullRank_heubergerMatrix v
  have hnoloop := not_hasLoops_of_unit v hv M hsub
  have he := unitVectorIsoSacg v M hsub
  refine SimpleGraph.Colorable.of_hom he.toHom ?_
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl
  · have hchi : (sacgGraph M).chromaticNumber = 2 :=
      (chromaticNumber_eq_two_iff_even_colSum (by decide) M hnoloop).mpr fun j ↦ Fin.elim0 j
    exact SimpleGraph.chromaticNumber_le_iff_colorable.mp (by rw [hchi]; norm_num)
  · exact SimpleGraph.chromaticNumber_le_iff_colorable.mp <| by
      rcases Int.even_or_odd (∑ i : Fin 4, M i 0) with hev | hod
      · rw [tomato_cage_even (by decide) M hnoloop hev]; norm_num
      · rw [tomato_cage_odd M hnoloop hod]; norm_num
  · by_cases hbip : (sacgGraph M).IsBipartite
    · have hle2 : (sacgGraph M).chromaticNumber ≤ 2 :=
        SimpleGraph.chromaticNumber_le_two_iff_isBipartite.mpr hbip
      exact SimpleGraph.chromaticNumber_le_iff_colorable.mp (hle2.trans (by norm_num))
    · by_cases hrows : HasNoZeroRows M
      · rcases thm_main_colorable_or_triTriangle M hrows hnoloop with hcol | htri
        · exact hcol
        · obtain ⟨P, U, a, b, c, hP, hU, _, hPMU⟩ := (isTriTriangleFour_iff M).mp htri
          obtain ⟨w, hw, hsub_w, ⟨e_wv⟩⟩ := signedPerm_unitVector_equiv v hv M hsub hP hU
          rw [hPMU] at hsub_w
          have hcol0 : w 0 + w 1 + w 2 = 0 := by
            have hm : triTriangleMatrix a b c 1 *ᵥ Pi.single 0 1 ∈
                heubergerSubgroup (triTriangleMatrix a b c 1) := ⟨Pi.single 0 1, rfl⟩
            rw [hsub_w, AddMonoidHom.mem_ker, tupleEvalHom_apply, Fin.sum_univ_four] at hm
            simpa [Matrix.mulVec, dotProduct] using hm
          have hcol1 : a • w 0 + b • w 1 + c • w 2 + w 3 = 0 := by
            have hm : triTriangleMatrix a b c 1 *ᵥ Pi.single 1 1 ∈
                heubergerSubgroup (triTriangleMatrix a b c 1) := ⟨Pi.single 1 1, rfl⟩
            rw [hsub_w, AddMonoidHom.mem_ker, tupleEvalHom_apply, Fin.sum_univ_four] at hm
            simpa [Matrix.mulVec, dotProduct] using hm
          have hw01 : ‖w 0 + w 1‖ = 1 := by
            rw [eq_neg_of_add_eq_zero_left hcol0, norm_neg, hw 2]
          have hinn : inner ℝ (w 0) (w 1) = -1 / 2 :=
            equilateral_inner_neg_half (w 0) (w 1) (hw 0) (hw 1) hw01
          let p : ℤ := c - a
          let q : ℤ := c - b
          have hw3_eq : w 3 = p • w 0 + q • w 1 := by
            have hw2 : c • w 2 = -(c • (w 0 + w 1)) := by
              have h : w 2 = -(w 0 + w 1) := by
                rw [eq_neg_iff_add_eq_zero]; rw [← hcol0]; abel
              rw [h, smul_neg]
            calc
              w 3 = -(a • w 0 + b • w 1 + c • w 2) := eq_neg_of_add_eq_zero_right hcol1
              _ = -(a • w 0 + b • w 1 + -(c • (w 0 + w 1))) := by rw [hw2]
              _ = p • w 0 + q • w 1 := by
                    dsimp [p, q]; rw [sub_smul, sub_smul, smul_add]; abel
          have hnorm3 : ((p ^ 2 - p * q + q ^ 2 : ℤ) : ℝ) = 1 := by
            rw [← zcombo_equilateral_norm_sq (w 0) (w 1) (hw 0) (hw 1) hinn, ← hw3_eq, hw 3]
            norm_num
          have hnorm3Z : p ^ 2 - p * q + q ^ 2 = 1 := by exact_mod_cast hnorm3
          have h2pq : (p - q) ^ 2 + p ^ 2 + q ^ 2 = 2 := by linarith
          have hp_bd : -1 ≤ p ∧ p ≤ 1 := by
            constructor <;> by_contra! h <;> nlinarith [sq_nonneg (p - q), sq_nonneg q]
          have hq_bd : -1 ≤ q ∧ q ≤ 1 := by
            constructor <;> by_contra! h <;> nlinarith [sq_nonneg (p - q), sq_nonneg p]
          have hw3_pm : w 3 = w 0 ∨ w 3 = -w 0 ∨ w 3 = w 1 ∨ w 3 = -w 1 ∨
              w 3 = w 2 ∨ w 3 = -w 2 := by
            have hw2_eq : w 2 = -w 0 - w 1 := by
              calc
                w 2 = (w 0 + w 1 + w 2) - (w 0 + w 1) := by abel
                _ = 0 - (w 0 + w 1) := by rw [hcol0]
                _ = -w 0 - w 1 := by abel
            rcases hp_bd with ⟨hp_lo, hp_hi⟩; rcases hq_bd with ⟨hq_lo, hq_hi⟩
            interval_cases p <;> interval_cases q <;> simp at h2pq <;> rw [hw3_eq] <;>
              simp only [one_smul, zero_smul, neg_smul, add_zero, zero_add]
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hw2_eq]; abel)))))
            · simp
            · simp
            · simp
            · simp
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hw2_eq]; abel)))))
          have hdpm : ∃ i : Fin 3, w (Fin.last 3) = w i.castSucc ∨
              w (Fin.last 3) = -w i.castSucc := by
            rcases hw3_pm with h | h | h | h | h | h
            · exact ⟨0, Or.inl h⟩
            · exact ⟨0, Or.inr h⟩
            · exact ⟨1, Or.inl h⟩
            · exact ⟨1, Or.inr h⟩
            · exact ⟨2, Or.inl h⟩
            · exact ⟨2, Or.inr h⟩
          obtain ⟨edrop⟩ := unitVectorCayleyGraph_drop_pm w hdpm
          have htri3 : (unitVectorCayleyGraph (fun i : Fin 3 ↦ w i.castSucc)).Colorable 3 :=
            triangular_triple_colorable_three _ (fun i ↦ hw i.castSucc) hcol0
          have hcol_w : (unitVectorCayleyGraph w).Colorable 3 := htri3.of_hom edrop.toHom
          have hcol_v : (unitVectorCayleyGraph v).Colorable 3 := hcol_w.of_hom e_wv.symm.toHom
          exact hcol_v.of_hom he.symm.toHom
      · rw [hasNoZeroRows_iff] at hrows; push Not at hrows
        obtain ⟨i₀, hzero⟩ := hrows
        let P := swapRowMatrix i₀ (3 : Fin 4)
        have hP := isSignedPermMatrix_swapRowMatrix i₀ (3 : Fin 4)
        obtain ⟨U, hU, hlt⟩ := exists_unimodular_lowerTriangular (by decide : 2 ≤ 4) (P * M)
        have h01 : (P * M * U) 0 1 = 0 := hlt 0 1 (by decide)
        have h3zero : ∀ j : Fin 2, (P * M * U) 3 j = 0 := fun j ↦ by
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          change (swapRowMatrix i₀ 3 * M) 3 0 * U 0 j +
            (swapRowMatrix i₀ 3 * M) 3 1 * U 1 j = 0
          simp only [swapRowMatrix_mul_apply, Equiv.swap_apply_right, hzero 0, hzero 1,
            zero_mul, add_zero]
        have hcol1_nz : (P * M * U) 1 1 ≠ 0 ∨ (P * M * U) 2 1 ≠ 0 := by
          by_contra! hzero1
          have hcol : Matrix.col ((P * M * U).map (Int.castRingHom ℚ)) 1 = 0 := by
            ext i; fin_cases i <;> simp [h01, hzero1.1, hzero1.2, h3zero 1]
          have hrk1 : Matrix.rank ((P * M * U).map (Int.castRingHom ℚ)) ≤ 1 := by
            rw [Matrix.rank_eq_finrank_span_cols]
            have hsp : Submodule.span ℚ
                (Set.range ((P * M * U).map (Int.castRingHom ℚ)).col) ≤
                Submodule.span ℚ {Matrix.col ((P * M * U).map (Int.castRingHom ℚ)) 0} := by
              rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
              rcases fin2_cases j with rfl | rfl
              · exact Submodule.subset_span rfl
              · rw [hcol]; exact Submodule.zero_mem _
            exact (Submodule.finrank_mono hsp).trans
              ((finrank_span_le_card _).trans
                (by rw [Set.toFinset_singleton, Finset.card_singleton]))
          obtain ⟨V, hUV, _⟩ := hU.exists_inv
          have hrank2 : Matrix.rank ((P * M * U).map (Int.castRingHom ℚ)) = 2 := by
            refine le_antisymm (Matrix.rank_le_width _) ?_
            have hPM : Matrix.rank ((P * M).map (Int.castRingHom ℚ)) = 2 := by
              refine le_antisymm (Matrix.rank_le_width _) ?_
              nth_rw 1 [← hrank, ← Matrix.one_mul M, ← hP.transpose_mul_self, Matrix.mul_assoc,
                Matrix.map_mul]
              exact Matrix.rank_mul_le_right _ _
            calc
              2 = Matrix.rank ((P * M).map (Int.castRingHom ℚ)) := hPM.symm
              _ = Matrix.rank (((P * M * U) * V).map (Int.castRingHom ℚ)) := by
                    rw [Matrix.mul_assoc, hUV, Matrix.mul_one]
              _ ≤ Matrix.rank ((P * M * U).map (Int.castRingHom ℚ)) := by
                    rw [Matrix.map_mul]; exact Matrix.rank_mul_le_left _ _
          omega
        obtain ⟨w, hw, hsub_w, _⟩ := signedPerm_unitVector_equiv v hv M hsub hP hU
        have hrel : (P * M * U) 1 1 • w 1 + (P * M * U) 2 1 • w 2 = 0 := by
          have hm : (P * M * U) *ᵥ Pi.single 1 1 ∈ heubergerSubgroup (P * M * U) :=
            ⟨Pi.single 1 1, rfl⟩
          rw [hsub_w, AddMonoidHom.mem_ker, tupleEvalHom_apply, Fin.sum_univ_four] at hm
          simpa [Matrix.mulVec, dotProduct, h01, h3zero 1] using hm
        have hw12 := unitVector_dep_pm (hw 1) (hw 2) hcol1_nz hrel
        let M' : Matrix (Fin 3) (Fin 2) ℤ :=
          Matrix.of fun i j ↦ (P * M * U) ((3 : Fin 4).succAbove i) j
        have hnoloop' : ¬ HasLoops (P * M * U) := by
          rwa [hasLoops_mul_unimodular _ hU, hasLoops_signedPerm_mul M hP]
        have hchi_del : (sacgGraph (P * M * U)).chromaticNumber =
            (sacgGraph M').chromaticNumber :=
          chromaticNumber_deleteZeroRow (by decide) (P * M * U) 3 h3zero hnoloop'
        have hsucc : ∀ i : Fin 3, (3 : Fin 4).succAbove i = i.castSucc := fun i ↦ by
          fin_cases i <;> rfl
        have hsub_M' : heubergerSubgroup M' =
            AddMonoidHom.ker (tupleEvalHom (fun i : Fin 3 ↦ w i.castSucc)) := by
          ext c
          simp only [mem_heubergerSubgroup_iff, AddMonoidHom.mem_ker]
          constructor
          · rintro ⟨u, rfl⟩
            have hmem : (P * M * U) *ᵥ u ∈ heubergerSubgroup (P * M * U) := ⟨u, rfl⟩
            rw [hsub_w, AddMonoidHom.mem_ker, tupleEvalHom_apply, Fin.sum_univ_castSucc] at hmem
            have hrow3 : ((P * M * U) *ᵥ u) (Fin.last 3) = 0 := by
              change ∑ j : Fin 2, (P * M * U) 3 j * u j = 0
              rw [Fin.sum_univ_two, h3zero 0, h3zero 1, zero_mul, zero_mul, add_zero]
            have hrow_i : ∀ i : Fin 3, (M' *ᵥ u) i = ((P * M * U) *ᵥ u) i.castSucc := fun i ↦ by
              change (∑ j : Fin 2, M' i j * u j) = ∑ j : Fin 2, (P * M * U) i.castSucc j * u j
              simp only [M', Matrix.of_apply, hsucc i]
            rw [hrow3, zero_smul, add_zero] at hmem
            rw [tupleEvalHom_apply]
            simp only [hrow_i]
            exact hmem
          · intro hc
            rw [tupleEvalHom_apply] at hc
            let c4 : Fin 4 → ℤ := fun i ↦ if h : i.1 < 3 then c ⟨i.1, h⟩ else 0
            have hcast : ∀ i : Fin 3, c4 i.castSucc = c i := fun i ↦ by
              simp [c4, Fin.is_lt]
            have hmem : c4 ∈ heubergerSubgroup (P * M * U) := by
              rw [hsub_w, AddMonoidHom.mem_ker, tupleEvalHom_apply, Fin.sum_univ_castSucc]
              have hlast : c4 (Fin.last 3) = 0 := by simp [c4]
              rw [hlast, zero_smul, add_zero]
              simpa only [hcast] using hc
            rcases hmem with ⟨u, hu⟩
            refine ⟨u, ?_⟩
            ext i
            have hi : ((P * M * U) *ᵥ u) i.castSucc = c i :=
              (congrFun hu i.castSucc).trans (hcast i)
            change ∑ j : Fin 2, M' i j * u j = c i
            change (∑ j : Fin 2, (P * M * U) i.castSucc j * u j) = c i at hi
            simpa only [M', Matrix.of_apply, hsucc i] using hi
        have he' := unitVectorIsoSacg (fun i : Fin 3 ↦ w i.castSucc) M' hsub_M'
        obtain ⟨edrop⟩ := unitVectorCayleyGraph_drop_pm (fun i : Fin 3 ↦ w i.castSucc) ⟨1, hw12⟩
        have hchi2 :
            (unitVectorCayleyGraph (fun i : Fin 2 ↦ w i.castSucc.castSucc)).chromaticNumber =
              2 :=
          unitVectorCayleyGraph_fin2_chromaticNumber _ fun i ↦ hw i.castSucc.castSucc
        have hchi_M' : (sacgGraph M').chromaticNumber = 2 := by
          rw [← le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom he'.toHom)
            (SimpleGraph.chromaticNumber_mono_of_hom he'.symm.toHom)]
          rw [le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom edrop.toHom)
            (SimpleGraph.chromaticNumber_mono_of_hom edrop.symm.toHom)]
          exact hchi2
        have hchi_PMU : (sacgGraph (P * M * U)).chromaticNumber = 2 := hchi_del.trans hchi_M'
        rw [chromaticNumber_mul_unimodular (P * M) hU, chromaticNumber_signedPerm_mul M hP]
          at hchi_PMU
        exact SimpleGraph.chromaticNumber_le_iff_colorable.mp (by rw [hchi_PMU]; norm_num)
  · obtain ⟨U, hU, hlt⟩ := exists_unimodular_lowerTriangular (by decide : 3 ≤ 4) M
    have h02 : (M * U) 0 2 = 0 := hlt 0 2 (by decide)
    have h12 : (M * U) 1 2 = 0 := hlt 1 2 (by decide)
    have hsub' : heubergerSubgroup (M * U) = AddMonoidHom.ker (tupleEvalHom v) := by
      rw [heubergerSubgroup_mul_unimodular M hU, hsub]
    have hcol2_nz : (M * U) 2 2 ≠ 0 ∨ (M * U) 3 2 ≠ 0 := by
      by_contra! hzero
      have hcol : Matrix.col ((M * U).map (Int.castRingHom ℚ)) 2 = 0 := by
        ext i; fin_cases i <;> simp [h02, h12, hzero.1, hzero.2]
      have hrk2 : Matrix.rank ((M * U).map (Int.castRingHom ℚ)) ≤ 2 := by
        rw [Matrix.rank_eq_finrank_span_cols]
        let S : Set (Fin 4 → ℚ) :=
          {Matrix.col ((M * U).map (Int.castRingHom ℚ)) 0,
           Matrix.col ((M * U).map (Int.castRingHom ℚ)) 1}
        have hsp : Submodule.span ℚ (Set.range ((M * U).map (Int.castRingHom ℚ)).col) ≤
            Submodule.span ℚ S := by
          rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
          rcases fin3_cases j with rfl | rfl | rfl
          · exact Submodule.subset_span (Set.mem_insert _ _)
          · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
          · rw [hcol]; exact Submodule.zero_mem _
        exact (Submodule.finrank_mono hsp).trans
          ((finrank_span_le_card _).trans (by
            simp only [S, Set.toFinset_insert, Set.toFinset_singleton]
            exact Finset.card_le_two))
      obtain ⟨V, hUV, _⟩ := hU.exists_inv
      have hrank3 : Matrix.rank ((M * U).map (Int.castRingHom ℚ)) = 3 := by
        refine le_antisymm (Matrix.rank_le_width _) ?_
        calc
          3 = Matrix.rank (M.map (Int.castRingHom ℚ)) := hrank.symm
          _ = Matrix.rank (((M * U) * V).map (Int.castRingHom ℚ)) := by
                rw [Matrix.mul_assoc, hUV, Matrix.mul_one]
          _ ≤ Matrix.rank ((M * U).map (Int.castRingHom ℚ)) := by
                rw [Matrix.map_mul]; exact Matrix.rank_mul_le_left _ _
      omega
    have hrel : (M * U) 2 2 • v 2 + (M * U) 3 2 • v 3 = 0 := by
      have hm : (M * U) *ᵥ Pi.single 2 1 ∈ heubergerSubgroup (M * U) := ⟨Pi.single 2 1, rfl⟩
      rw [hsub', AddMonoidHom.mem_ker, tupleEvalHom_apply, Fin.sum_univ_four] at hm
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h02, h12] using hm
    have hv23 := unitVector_dep_pm (hv 2) (hv 3) hcol2_nz hrel
    obtain ⟨edrop⟩ := unitVectorCayleyGraph_drop_pm v ⟨2, hv23⟩
    have hcol3 : (unitVectorCayleyGraph v).Colorable 3 :=
      (unitVectorCayleyGraph_fin3_colorable_three _ fun i ↦ hv i.castSucc).of_hom edrop.toHom
    exact hcol3.of_hom he.symm.toHom
  · exact False.elim (rank_eq_card_sacg_finite_absurd (by decide) v hv M hsub hrank rfl)

/-- Corollary 1.1: $\chi_{\max}(1) = \chi_{\max}(2) = 2$ and
$\chi_{\max}(3) = \chi_{\max}(4) = 3$. -/
theorem cor_main :
    chiMax 1 = 2 ∧ chiMax 2 = 2 ∧ chiMax 3 = 3 ∧ chiMax 4 = 3 := by
  have h1 : chiMax 1 = 2 := by
    rw [chiMax_def]
    refine le_antisymm (sSup_le ?_) ?_
    · rintro c ⟨v, hv, rfl⟩
      rw [unitVectorCayleyGraph_fin1_chromaticNumber v hv]
    · let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have he0 : ‖e0‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [e0]
      have h2 := unitVectorCayleyGraph_fin1_chromaticNumber (fun _ : Fin 1 ↦ e0) (fun _ ↦ he0)
      rw [← h2]
      exact le_csSup (OrderTop.bddAbove _) ⟨fun _ ↦ e0, fun _ ↦ he0, rfl⟩
  have h2 : chiMax 2 = 2 := by
    rw [chiMax_def]
    refine le_antisymm (sSup_le ?_) ?_
    · rintro c ⟨v, hv, rfl⟩
      rw [unitVectorCayleyGraph_fin2_chromaticNumber v hv]
    · rw [← h1]
      exact chiMax_mono (by decide)
  have h4le : chiMax 4 ≤ 3 := by
    rw [chiMax_def]
    refine sSup_le ?_
    rintro c ⟨v, hv, rfl⟩
    exact (unitVectorCayleyGraph_fin4_colorable_three v hv).chromaticNumber_le
  have h3ge : (3 : ℕ∞) ≤ chiMax 3 := by
    let v : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2],
        WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2]]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    have hv : ∀ i : Fin 3, ‖v i‖ = 1 := fun i ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      fin_cases i <;> simp only [v, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Matrix.cons_val_fin_one, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
      · norm_num
      · conv_rhs => rw [← Real.sqrt_one]
        congr 1; linear_combination 1 / 4 * h3
      · conv_rhs => rw [← Real.sqrt_one]
        congr 1; linear_combination 1 / 4 * h3
    have hsum : v 0 + v 1 + v 2 = 0 := by
      ext i; fin_cases i <;> simp [v] <;> ring
    let p₀ : unitVectorGroup v := 0
    let p₁ : unitVectorGroup v := ⟨v 0, AddSubgroup.subset_closure ⟨0, rfl⟩⟩
    let p₂ : unitVectorGroup v := ⟨v 0 + v 1, (unitVectorGroup v).add_mem
      (AddSubgroup.subset_closure ⟨0, rfl⟩) (AddSubgroup.subset_closure ⟨1, rfl⟩)⟩
    have hv_ne0 : ∀ i : Fin 3, v i ≠ 0 := fun i h0 ↦ by
      have := hv i; rw [h0, norm_zero] at this; norm_num at this
    have hadj01 : (unitVectorCayleyGraph v).Adj p₀ p₁ := by
      rw [unitVectorCayleyGraph_adj_iff]
      refine ⟨fun h0 ↦ hv_ne0 0 (by simpa [p₀, p₁] using congrArg Subtype.val h0.symm),
        0, Or.inl (by simp [p₀, p₁])⟩
    have hadj12 : (unitVectorCayleyGraph v).Adj p₁ p₂ := by
      rw [unitVectorCayleyGraph_adj_iff]
      refine ⟨fun h0 ↦ hv_ne0 1 ?_, 1, Or.inl (by simp [p₁, p₂])⟩
      have h0' := congrArg Subtype.val h0
      dsimp [p₁, p₂] at h0'
      calc
        v 1 = (v 0 + v 1) - v 0 := by abel
        _ = v 0 - v 0 := by rw [← h0']
        _ = 0 := sub_self _
    have hadj02 : (unitVectorCayleyGraph v).Adj p₀ p₂ := by
      rw [unitVectorCayleyGraph_adj_iff]
      have h2eq : v 0 + v 1 = -v 2 := eq_neg_of_add_eq_zero_left hsum
      refine ⟨fun h0 ↦ hv_ne0 2 (by
        have := congrArg Subtype.val h0.symm
        dsimp [p₀, p₂] at this
        rw [h2eq] at this
        exact neg_eq_zero.mp this), 2, Or.inr (by simp [p₀, p₂, h2eq])⟩
    have hnot2 : ¬ (unitVectorCayleyGraph v).Colorable 2 := by
      rintro ⟨κ⟩
      have h01 := κ.valid hadj01
      have h12 := κ.valid hadj12
      have h02 := κ.valid hadj02
      omega
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable] at hnot2
    have hlt : (2 : ℕ∞) < (unitVectorCayleyGraph v).chromaticNumber := by
      simpa only [show ((2 : ℕ) : ℕ∞) = 2 by rfl] using lt_of_not_ge hnot2
    have hge3 : (3 : ℕ∞) ≤ (unitVectorCayleyGraph v).chromaticNumber :=
      Order.add_one_le_of_lt hlt
    rw [chiMax_def]
    exact hge3.trans (le_csSup (OrderTop.bddAbove _) ⟨v, hv, rfl⟩)
  have h34 := chiMax_mono (show 3 ≤ 4 by decide)
  exact ⟨h1, h2, le_antisymm (h34.trans h4le) h3ge, le_antisymm h4le (h3ge.trans h34)⟩

/-! ### Finite Connected Planar Unit-Distance Graphs and Moser's Spindle -/

/-- Every connected finite planar unit-distance graph `X` is isomorphic to a subgraph
(`SimpleGraph.Copy`) of `unitVectorCayleyGraph v` for finitely many plane unit vectors `v`. -/
theorem connected_finite_unitDist_subgraph_unitVectorCayleyGraph
    {V : Type*} [Finite V] (X : SimpleGraph V) (hconn : X.Connected)
    (U : X.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2))) :
    ∃ (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin n, ‖v i‖ = 1) ∧ Nonempty (X.Copy (unitVectorCayleyGraph v)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let n : ℕ := X.edgeFinset.card
  let eEquiv : X.edgeFinset ≃ Fin n := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let endpts : Fin n → V × V := fun i ↦ Quot.out (eEquiv.symm i).1
  let v : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ U.p (endpts i).2 - U.p (endpts i).1
  have hendpts_eq : ∀ i : Fin n, s((endpts i).1, (endpts i).2) = (eEquiv.symm i).1 :=
    fun i ↦ Quot.out_eq (eEquiv.symm i).1
  have hv_norm : ∀ i : Fin n, ‖v i‖ = 1 := fun i ↦ by
    have hmem : (eEquiv.symm i).1 ∈ X.edgeFinset := (eEquiv.symm i).2
    rw [X.mem_edgeFinset, ← hendpts_eq i, X.mem_edgeSet] at hmem
    have hdist : Dist.dist (U.p (endpts i).1) (U.p (endpts i).2) = 1 := U.unit_dist hmem
    simpa [v, dist_eq_norm, norm_sub_rev] using hdist
  have hadj_step : ∀ {a b : V}, X.Adj a b →
      ∃ i : Fin n, U.p b - U.p a = v i ∨ U.p b - U.p a = -v i := fun {a b} hab ↦ by
    let e : X.edgeFinset := ⟨s(a, b), X.mem_edgeFinset.mpr hab⟩
    let i : Fin n := eEquiv e
    have heq : s((endpts i).1, (endpts i).2) = s(a, b) := by
      have := hendpts_eq i
      simpa [i, e] using this
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨i, Or.inl (by simp [v, h1, h2])⟩
    · exact ⟨i, Or.inr (by simp [v, h1, h2])⟩
  let p₀ : V := hconn.nonempty.some
  have hmem_walk : ∀ {u w : V}, X.Walk u w → U.p w - U.p u ∈ unitVectorGroup v := by
    intro u w walk
    induction walk with
    | nil => simp
    | @cons a b c hab _ ih =>
      obtain ⟨i, hi | hi⟩ := hadj_step hab
      · have hdiff : U.p c - U.p a = (U.p c - U.p b) + v i := by rw [← hi]; abel
        rw [hdiff]
        exact (unitVectorGroup v).add_mem ih (AddSubgroup.subset_closure ⟨i, rfl⟩)
      · have hdiff : U.p c - U.p a = (U.p c - U.p b) - v i := by
          calc
            U.p c - U.p a = (U.p c - U.p b) + (U.p b - U.p a) := by abel
            _ = (U.p c - U.p b) - v i := by rw [hi]; abel
        rw [hdiff]
        exact (unitVectorGroup v).sub_mem ih (AddSubgroup.subset_closure ⟨i, rfl⟩)
  have hmem_grp : ∀ w : V, U.p w - U.p p₀ ∈ unitVectorGroup v := fun w ↦ by
    obtain ⟨walk⟩ := hconn.preconnected p₀ w
    exact hmem_walk walk
  refine ⟨n, v, hv_norm, ⟨{
    toHom := {
      toFun := fun w ↦ ⟨U.p w - U.p p₀, hmem_grp w⟩
      map_rel' := fun {a b} hab ↦ by
        rw [unitVectorCayleyGraph_adj_iff]
        refine ⟨fun heq ↦ X.ne_of_adj hab (U.p.injective ?_), ?_⟩
        · exact sub_left_inj.mp (congrArg Subtype.val heq)
        · obtain ⟨i, hi | hi⟩ := hadj_step hab
          · exact ⟨i, Or.inl (by
              dsimp only
              rw [neg_sub, add_comm (U.p p₀ - U.p a), sub_add_sub_cancel, hi])⟩
          · exact ⟨i, Or.inr (by
              dsimp only
              rw [neg_sub, add_comm (U.p p₀ - U.p a), sub_add_sub_cancel, hi])⟩
    }
    injective' := fun a b hab ↦ U.p.injective (sub_left_inj.mp (congrArg Subtype.val hab))
  }⟩⟩

private theorem colorable_nine_unitDistGraph_plane :
    (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 2))).Colorable 9 := by
  let c : EuclideanSpace ℝ (Fin 2) → ZMod 3 × ZMod 3 :=
    fun x ↦ ((Int.floor (2 * x 0) : ZMod 3), (Int.floor (2 * x 1) : ZMod 3))
  have hc : ∀ {x y : EuclideanSpace ℝ (Fin 2)},
      (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 2))).Adj x y → c x ≠ c y := by
    intro x y hadj heq
    rw [SimpleGraph.unitDistGraph_adj, dist_eq_norm] at hadj
    have hsq1 : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1 := by
      have hsq := congrArg (· ^ 2) hadj
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hcoord : ∀ i : Fin 2, |x i - y i| ≤ 1 := fun i ↦ by
      have hle : (x i - y i) ^ 2 ≤ 1 := by
        rcases fin2_cases i with rfl | rfl <;>
          nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hfl : ∀ i : Fin 2, Int.floor (2 * x i) = Int.floor (2 * y i) := fun i ↦ by
      have hmod : (Int.floor (2 * x i) : ZMod 3) = (Int.floor (2 * y i) : ZMod 3) := by
        rcases fin2_cases i with rfl | rfl
        · exact congrArg Prod.fst heq
        · exact congrArg Prod.snd heq
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ 3).mp hmod)
      have hxb := Int.floor_le (2 * x i)
      have hxu := Int.lt_floor_add_one (2 * x i)
      have hyb := Int.floor_le (2 * y i)
      have hyu := Int.lt_floor_add_one (2 * y i)
      have hci := abs_le.mp (hcoord i)
      have hk0 : k = 0 := by
        by_contra hkne
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have hkZ : ⌊2 * y i⌋ - ⌊2 * x i⌋ ≤ -3 := by omega
          have hkR : (⌊2 * y i⌋ : ℝ) - (⌊2 * x i⌋ : ℝ) ≤ -3 := by exact_mod_cast hkZ
          linarith
        · have hkZ : 3 ≤ ⌊2 * y i⌋ - ⌊2 * x i⌋ := by omega
          have hkR : (3 : ℝ) ≤ (⌊2 * y i⌋ : ℝ) - (⌊2 * x i⌋ : ℝ) := by exact_mod_cast hkZ
          linarith
      omega
    have h0b := Int.floor_le (2 * x 0); have h0u := Int.lt_floor_add_one (2 * x 0)
    have h0yb := Int.floor_le (2 * y 0); have h0yu := Int.lt_floor_add_one (2 * y 0)
    have h1b := Int.floor_le (2 * x 1); have h1u := Int.lt_floor_add_one (2 * x 1)
    have h1yb := Int.floor_le (2 * y 1); have h1yu := Int.lt_floor_add_one (2 * y 1)
    rw [← hfl 0] at h0yb h0yu
    rw [← hfl 1] at h1yb h1yu
    have hd0 : |x 0 - y 0| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hd1 : |x 1 - y 1| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsq0 : (x 0 - y 0) ^ 2 < 1 / 4 := by
      have := mul_self_lt_mul_self (abs_nonneg _) hd0
      rw [← sq, sq_abs] at this; linarith
    have hsq1' : (x 1 - y 1) ^ 2 < 1 / 4 := by
      have := mul_self_lt_mul_self (abs_nonneg _) hd1
      rw [← sq, sq_abs] at this; linarith
    linarith
  have hcol := (SimpleGraph.Coloring.mk c hc).colorable
  simpa only [Fintype.card_prod, ZMod.card] using hcol

/-- Via the de Bruijn–Erdős compactness theorem (`SimpleGraph.colorable_iff_forall_finite_induce`),
$\chi(\mathbb{R}^2) = \chi_{\max}(n)$ for all sufficiently large $n$ (`Section 1`, line 186). -/
theorem chromaticNumber_unitDistGraph_plane_eq_chiMax_of_large :
    ∃ N : ℕ, ∀ n ≥ N,
      chiMax n = (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 2))).chromaticNumber := by
  have hle_chi : ∀ m : ℕ,
      chiMax m ≤ (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 2))).chromaticNumber := by
    intro m
    rw [chiMax_def]
    refine sSup_le ?_
    rintro c ⟨v, hv, rfl⟩
    let f : unitVectorCayleyGraph v →g SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 2)) :=
      { toFun := Subtype.val
        map_rel' := fun {x y} hadj ↦ by
          rw [unitVectorCayleyGraph_adj_iff] at hadj
          rw [SimpleGraph.unitDistGraph_adj, dist_eq_norm]
          rcases hadj with ⟨_, i, hi | hi⟩
          · rw [← norm_neg, neg_sub, sub_eq_add_neg, add_comm, hi, hv i]
          · rw [← norm_neg, neg_sub, sub_eq_add_neg, add_comm, hi, norm_neg, hv i] }
    exact SimpleGraph.chromaticNumber_mono_of_hom f
  let χ : ℕ∞ := (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 2))).chromaticNumber
  have hχ_le9 : χ ≤ (9 : ℕ) := colorable_nine_unitDistGraph_plane.chromaticNumber_le
  have hχ_ge4 : (4 : ℕ∞) ≤ χ := SimpleGraph.four_le_chromaticNumber_unitDistGraph_plane
  have hχ_ne_top : χ ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hχ_le9
  let k : ℕ := χ.toNat
  have hk_eq : (k : ℕ∞) = χ := ENat.natCast_toNat hχ_ne_top
  have hk_ge4 : 4 ≤ k := by exact_mod_cast (hk_eq ▸ hχ_ge4)
  have hnot_col : ¬ (SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 2))).Colorable (k - 1) := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable]
    intro hle
    have h1 : (k : ℕ∞) ≤ ((k - 1 : ℕ) : ℕ∞) := hk_eq.symm ▸ hle
    have h2 : k ≤ k - 1 := by exact_mod_cast h1
    omega
  rw [SimpleGraph.colorable_iff_forall_finite_induce] at hnot_col
  push Not at hnot_col
  obtain ⟨S₀, hS₀_fin, hS₀_nc⟩ := hnot_col
  have : Finite S₀ := hS₀_fin.to_subtype
  obtain ⟨W, _, hW_conn, hW_nc, _⟩ :=
    SimpleGraph.exists_connected_induce_ncard_neighborSet_ge_of_not_colorable hS₀_nc
  let X := ((SimpleGraph.unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce S₀).induce W
  let U : X.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2)) :=
    { p := ⟨fun w ↦ w.1.1, fun a b hab ↦ Subtype.ext (Subtype.ext hab)⟩
      unit_dist := fun hadj ↦ SimpleGraph.unitDistGraph_adj.mp hadj }
  obtain ⟨N, v, hv, ⟨hcopy⟩⟩ :=
    connected_finite_unitDist_subgraph_unitVectorCayleyGraph X hW_conn U
  have hN_nc : ¬ (unitVectorCayleyGraph v).Colorable (k - 1) := fun hcol ↦
    hW_nc (hcol.of_hom hcopy.toHom)
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable] at hN_nc
  have hN_lt : ((k - 1 : ℕ) : ℕ∞) < (unitVectorCayleyGraph v).chromaticNumber :=
    lt_of_not_ge hN_nc
  have hN_ge : (k : ℕ∞) ≤ (unitVectorCayleyGraph v).chromaticNumber := by
    have hsucc : ((k - 1 : ℕ) : ℕ∞) + 1 = (k : ℕ∞) := by
      norm_cast
      omega
    simpa only [hsucc] using Order.add_one_le_of_lt hN_lt
  refine ⟨N, fun n hn ↦ le_antisymm (hle_chi n) ?_⟩
  calc
    χ = (k : ℕ∞) := hk_eq.symm
    _ ≤ (unitVectorCayleyGraph v).chromaticNumber := hN_ge
    _ ≤ chiMax N := by
          rw [chiMax_def]
          exact le_csSup (OrderTop.bddAbove _) ⟨v, hv, rfl⟩
    _ ≤ chiMax n := chiMax_mono hn

/-- Taking $v_1, \dots, v_7$ to be the seven edge directions of Moser's spindle gives
$\chi_{\max}(7) \ge 4$ (`Section 1`, line 188). -/
theorem four_le_chiMax_seven : (4 : ℕ∞) ≤ chiMax 7 := by
  let P := SimpleGraph.moserSpindlePoint
  let v : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
    ![P 1 - P 0, P 2 - P 0, P 2 - P 1, P 4 - P 0, P 5 - P 0, P 5 - P 4, P 6 - P 3]
  have hunit : ∀ a b : Fin 7, SimpleGraph.moserSpindle.Adj a b → ‖P b - P a‖ = 1 :=
    fun a b hab ↦ by
      have hd := (SimpleGraph.moserSpindle_adj_iff_dist_eq_one a b).mp hab
      simpa [P, dist_eq_norm, norm_sub_rev] using hd
  have hv_norm : ∀ i : Fin 7, ‖v i‖ = 1 := fun i ↦ by
    fin_cases i
    · exact hunit 0 1 (by decide)
    · exact hunit 0 2 (by decide)
    · exact hunit 1 2 (by decide)
    · exact hunit 0 4 (by decide)
    · exact hunit 0 5 (by decide)
    · exact hunit 4 5 (by decide)
    · exact hunit 3 6 (by decide)
  have hd31 : P 3 - P 1 = P 2 - P 0 := by
    ext k; fin_cases k <;> simp [P] <;> ring
  have hd32 : P 3 - P 2 = P 1 - P 0 := by
    ext k; fin_cases k <;> simp [P] <;> ring
  have hd31' : SimpleGraph.moserDiamondPoint 3 - SimpleGraph.moserDiamondPoint 1 =
      SimpleGraph.moserDiamondPoint 2 - SimpleGraph.moserDiamondPoint 0 := hd31
  have hd32' : SimpleGraph.moserDiamondPoint 3 - SimpleGraph.moserDiamondPoint 2 =
      SimpleGraph.moserDiamondPoint 1 - SimpleGraph.moserDiamondPoint 0 := hd32
  have hd64 : P 6 - P 4 = P 5 - P 0 := by
    have h0 : P 0 = 0 := by ext k; fin_cases k <;> simp [P]
    have h0' : SimpleGraph.moserDiamondPoint 0 = 0 := h0
    calc
      P 6 - P 4 = SimpleGraph.moserRotation (SimpleGraph.moserDiamondPoint 3) -
          SimpleGraph.moserRotation (SimpleGraph.moserDiamondPoint 1) := rfl
      _ = SimpleGraph.moserRotation (SimpleGraph.moserDiamondPoint 3 -
          SimpleGraph.moserDiamondPoint 1) := (map_sub _ _ _).symm
      _ = SimpleGraph.moserRotation (SimpleGraph.moserDiamondPoint 2 -
          SimpleGraph.moserDiamondPoint 0) := by rw [← hd31']
      _ = SimpleGraph.moserRotation (SimpleGraph.moserDiamondPoint 2) -
          SimpleGraph.moserRotation (SimpleGraph.moserDiamondPoint 0) := map_sub _ _ _
      _ = P 5 - P 0 := by
            have hrot0 : SimpleGraph.moserRotation (SimpleGraph.moserDiamondPoint 0) = 0 := by
              rw [h0', map_zero]
            rw [hrot0, ← h0]; rfl
  have hd65 : P 6 - P 5 = P 4 - P 0 := by
    have h0 : P 0 = 0 := by ext k; fin_cases k <;> simp [P]
    have h0' : SimpleGraph.moserDiamondPoint 0 = 0 := h0
    calc
      P 6 - P 5 = SimpleGraph.moserRotation (SimpleGraph.moserDiamondPoint 3) -
          SimpleGraph.moserRotation (SimpleGraph.moserDiamondPoint 2) := rfl
      _ = SimpleGraph.moserRotation (SimpleGraph.moserDiamondPoint 3 -
          SimpleGraph.moserDiamondPoint 2) := (map_sub _ _ _).symm
      _ = SimpleGraph.moserRotation (SimpleGraph.moserDiamondPoint 1 -
          SimpleGraph.moserDiamondPoint 0) := by rw [← hd32']
      _ = SimpleGraph.moserRotation (SimpleGraph.moserDiamondPoint 1) -
          SimpleGraph.moserRotation (SimpleGraph.moserDiamondPoint 0) := map_sub _ _ _
      _ = P 4 - P 0 := by
            have hrot0 : SimpleGraph.moserRotation (SimpleGraph.moserDiamondPoint 0) = 0 := by
              rw [h0', map_zero]
            rw [hrot0, ← h0]; rfl
  have hadj_v : ∀ a b : Fin 7, SimpleGraph.moserSpindle.Adj a b →
      ∃ i : Fin 7, P b - P a = v i ∨ P b - P a = -v i := fun a b hab ↦ by
    have hflip : ∀ i : Fin 7, P a - P b = v i →
        P b - P a = v i ∨ P b - P a = -v i := fun i h ↦
      Or.inr (by rw [← h]; abel)
    fin_cases a <;> fin_cases b <;> simp at hab
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨1, Or.inl rfl⟩
    · exact ⟨3, Or.inl rfl⟩
    · exact ⟨4, Or.inl rfl⟩
    · exact ⟨0, Or.inr (by simp [v])⟩
    · exact ⟨2, Or.inl rfl⟩
    · exact ⟨1, Or.inl (by simpa [v] using hd31)⟩
    · exact ⟨1, Or.inr (by simp [v])⟩
    · exact ⟨2, Or.inr (by simp [v])⟩
    · exact ⟨0, Or.inl (by simpa [v] using hd32)⟩
    · exact ⟨1, hflip 1 (by simpa [v] using hd31)⟩
    · exact ⟨0, hflip 0 (by simpa [v] using hd32)⟩
    · exact ⟨6, Or.inl rfl⟩
    · exact ⟨3, Or.inr (by simp [v])⟩
    · exact ⟨5, Or.inl rfl⟩
    · exact ⟨4, Or.inl (by simpa [v] using hd64)⟩
    · exact ⟨4, Or.inr (by simp [v])⟩
    · exact ⟨5, Or.inr (by simp [v])⟩
    · exact ⟨3, Or.inl (by simpa [v] using hd65)⟩
    · exact ⟨6, Or.inr (by simp [v])⟩
    · exact ⟨4, hflip 4 (by simpa [v] using hd64)⟩
    · exact ⟨3, hflip 3 (by simpa [v] using hd65)⟩
  have hmem_grp : ∀ a : Fin 7, P a - P 0 ∈ unitVectorGroup v := fun a ↦ by
    fin_cases a
    · simp
    · exact AddSubgroup.subset_closure ⟨0, rfl⟩
    · exact AddSubgroup.subset_closure ⟨1, rfl⟩
    · have h3 : P 3 - P 0 = v 0 + v 1 := by
        rw [show P 3 - P 0 = (P 3 - P 1) + (P 1 - P 0) by abel, hd31]
        dsimp [v]; abel
      change P 3 - P 0 ∈ unitVectorGroup v
      rw [h3]
      exact (unitVectorGroup v).add_mem (AddSubgroup.subset_closure ⟨0, rfl⟩)
        (AddSubgroup.subset_closure ⟨1, rfl⟩)
    · exact AddSubgroup.subset_closure ⟨3, rfl⟩
    · exact AddSubgroup.subset_closure ⟨4, rfl⟩
    · have h6 : P 6 - P 0 = v 6 + (v 0 + v 1) := by
        rw [show P 6 - P 0 = (P 6 - P 3) + ((P 3 - P 1) + (P 1 - P 0)) by abel, hd31]
        dsimp [v]; abel
      change P 6 - P 0 ∈ unitVectorGroup v
      rw [h6]
      exact (unitVectorGroup v).add_mem (AddSubgroup.subset_closure ⟨6, rfl⟩)
        ((unitVectorGroup v).add_mem (AddSubgroup.subset_closure ⟨0, rfl⟩)
          (AddSubgroup.subset_closure ⟨1, rfl⟩))
  let copyMoser : SimpleGraph.moserSpindle.Copy (unitVectorCayleyGraph v) :=
    { toHom :=
        { toFun := fun a ↦ ⟨P a - P 0, hmem_grp a⟩
          map_rel' := fun {a b} hab ↦ by
            rw [unitVectorCayleyGraph_adj_iff]
            refine ⟨fun heq ↦ SimpleGraph.moserSpindle.ne_of_adj hab
              (SimpleGraph.moserSpindlePoint_injective
                (sub_left_inj.mp (congrArg Subtype.val heq))), ?_⟩
            obtain ⟨i, hi | hi⟩ := hadj_v a b hab
            · exact ⟨i, Or.inl (by
                dsimp only
                rw [neg_sub, add_comm (P 0 - P a), sub_add_sub_cancel, hi])⟩
            · exact ⟨i, Or.inr (by
                dsimp only
                rw [neg_sub, add_comm (P 0 - P a), sub_add_sub_cancel, hi])⟩ }
      injective' := fun a b hab ↦
        SimpleGraph.moserSpindlePoint_injective (sub_left_inj.mp (congrArg Subtype.val hab)) }
  calc
    (4 : ℕ∞) = SimpleGraph.moserSpindle.chromaticNumber :=
      SimpleGraph.chromaticNumber_moserSpindle.symm
    _ ≤ (unitVectorCayleyGraph v).chromaticNumber :=
      SimpleGraph.chromaticNumber_mono_of_hom copyMoser.toHom
    _ ≤ chiMax 7 := by
      rw [chiMax_def]
      exact le_csSup (OrderTop.bddAbove _) ⟨v, hv_norm, rfl⟩

end Papers.arxiv_2511_10813
