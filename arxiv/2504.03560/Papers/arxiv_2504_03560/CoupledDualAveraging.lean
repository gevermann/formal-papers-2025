module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Bart P. G. Van Parys,
   Henry Lam, Michael I. Jordan, "Stochastic Optimization with Optimal Importance Sampling",
   arXiv:2504.03560, https://arxiv.org/abs/2504.03560. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03560.AdaptiveVarianceObj
public import Mathlib.Probability.Process.Filtration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Coupled Single-Loop Dual Averaging over `Θ × ℳ`

Joint Euclidean block product `jointVec` / `jointSet`, equivalence of coupled Nesterov dual
averaging over `Θ × ℳ` with decoupled `ndaStep` recursions, and adaptedness of the coupled
iterates and stochastic gradients (`arXiv:2504.03560`, Section 4) under standard Lean axioms.
-/

public section
open Bornology Filter InnerProductSpace MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2504_03560
attribute [local simp] activeMatrix_apply toEuclideanLin_activeMatrix_apply activeRhs_apply
  inactiveMatrix_apply inactiveRhs_apply mem_polyhedron_iff mem_activeFinset_iff
  mem_inactiveFinset_iff mem_activeNullspace_iff activeProjector_comp_self
  activeProjector_apply_idem activeProjector_comp_adjoint_activeMatrix
  toEuclideanLin_activeProjectorMatrix expectedObj_apply stochGrad_apply hessianLin_apply
  toEuclideanLin_hessianMatrix rmSAIter_zero rmSAIter_succ prSAIter_zero prSAIter_succ
  ndaAvg_apply ndaProxObj_apply ndaStep_univ ndaIter_zero ndaIter_succ projHessian_apply
  toEuclideanLin_projHessianPseudoInvMatrix rnISStochGrad_apply paramISStochGrad_apply
  expTiltCgf_apply expTiltRatio_apply expTiltMeasure_apply_eq nqeObj_apply isVarLoss_apply
  isVarObj_apply isVarStochGrad_apply
local notation:1024 "EucV " n:1024 => EuclideanSpace ℝ (Fin n)
local notation:1024 "Mat " m:1024 n:1024 => Matrix (Fin m) (Fin n) ℝ

variable {p s r q m : ℕ}

/-! ### 1. Joint Euclidean Carrier and Coupled Single-Loop Dual Averaging -/

section JointVec
private lemma jointVec_ext_cases {z₁ z₂ : EucV (s + m)}
    (h₁ : ∀ i : Fin s, z₁ (Fin.castAdd m i) = z₂ (Fin.castAdd m i))
    (h₂ : ∀ j : Fin m, z₁ (Fin.natAdd s j) = z₂ (Fin.natAdd s j)) : z₁ = z₂ := by
  ext k
  obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := Fin.addCases (m := s) (n := m)
    (motive := fun k ↦ (∃ i, k = Fin.castAdd m i) ∨ ∃ j, k = Fin.natAdd s j)
    (fun i ↦ Or.inl ⟨i, rfl⟩) (fun j ↦ Or.inr ⟨j, rfl⟩) k
  · exact h₁ i
  · exact h₂ j

/-- Block-concatenated joint vector `(u, v)` in `EuclideanSpace ℝ (Fin (s + m))`. -/
def jointVec (u : EucV s) (v : EucV m) : EucV (s + m) := toLp 2 (Fin.append u.ofLp v.ofLp)
theorem jointVec_def :
    jointVec (s := s) (m := m) = fun u v ↦ toLp 2 (Fin.append u.ofLp v.ofLp) := by rfl
@[local simp] theorem ofLp_jointVec (u : EucV s) (v : EucV m) :
    (jointVec u v).ofLp = Fin.append u.ofLp v.ofLp := by rfl

/-- First block projection `Fin (s + m) → Fin s` on `EuclideanSpace`. -/
def jointFst (z : EucV (s + m)) : EucV s := toLp 2 fun i ↦ z (Fin.castAdd m i)
theorem jointFst_def :
    jointFst (s := s) (m := m) = fun z ↦ toLp 2 fun i ↦ z (Fin.castAdd m i) := by rfl
@[local simp] theorem jointFst_apply (z : EucV (s + m)) (i : Fin s) :
    jointFst z i = z (Fin.castAdd m i) := by rfl

/-- Second block projection `Fin (s + m) → Fin m` on `EuclideanSpace`. -/
def jointSnd (z : EucV (s + m)) : EucV m := toLp 2 fun j ↦ z (Fin.natAdd s j)
theorem jointSnd_def :
    jointSnd (s := s) (m := m) = fun z ↦ toLp 2 fun j ↦ z (Fin.natAdd s j) := by rfl
@[local simp] theorem jointSnd_apply (z : EucV (s + m)) (j : Fin m) :
    jointSnd z j = z (Fin.natAdd s j) := by rfl

@[local simp] theorem jointFst_jointVec (u : EucV s) (v : EucV m) :
    jointFst (jointVec u v) = u := by ext i; simp [Fin.append_left]

@[local simp] theorem jointSnd_jointVec (u : EucV s) (v : EucV m) :
    jointSnd (jointVec u v) = v := by ext j; simp [Fin.append_right]

@[local simp] theorem jointVec_jointFst_jointSnd (z : EucV (s + m)) :
    jointVec (jointFst z) (jointSnd z) = z :=
  jointVec_ext_cases (fun i ↦ by simp [Fin.append_left]) (fun j ↦ by simp [Fin.append_right])

@[local simp] theorem jointVec_zero : jointVec (0 : EucV s) (0 : EucV m) = 0 :=
  jointVec_ext_cases (fun i ↦ by simp [Fin.append_left]) (fun j ↦ by simp [Fin.append_right])

@[local simp] theorem jointVec_add (u₁ u₂ : EucV s) (v₁ v₂ : EucV m) :
    jointVec (u₁ + u₂) (v₁ + v₂) = jointVec u₁ v₁ + jointVec u₂ v₂ :=
  jointVec_ext_cases (fun i ↦ by simp [Fin.append_left]) (fun j ↦ by simp [Fin.append_right])

@[local simp] theorem jointVec_neg (u : EucV s) (v : EucV m) :
    jointVec (-u) (-v) = -jointVec u v :=
  jointVec_ext_cases (fun i ↦ by simp [Fin.append_left]) (fun j ↦ by simp [Fin.append_right])

@[local simp] theorem jointVec_sub (u₁ u₂ : EucV s) (v₁ v₂ : EucV m) :
    jointVec (u₁ - u₂) (v₁ - v₂) = jointVec u₁ v₁ - jointVec u₂ v₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, jointVec_add, jointVec_neg]; rfl

@[local simp] theorem jointVec_smul (c : ℝ) (u : EucV s) (v : EucV m) :
    jointVec (c • u) (c • v) = c • jointVec u v :=
  jointVec_ext_cases (fun i ↦ by simp [Fin.append_left]) (fun j ↦ by simp [Fin.append_right])

@[local simp] theorem inner_jointVec (u₁ u₂ : EucV s) (v₁ v₂ : EucV m) :
    ⟪jointVec u₁ v₁, jointVec u₂ v₂⟫ = ⟪u₁, u₂⟫ + ⟪v₁, v₂⟫ := by
  simp only [PiLp.inner_apply, ofLp_jointVec]
  rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

@[local simp] theorem norm_jointVec_sq (u : EucV s) (v : EucV m) :
    ‖jointVec u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_jointVec, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Canonical linear isometry equivalence `WithLp 2 (EucV s × EucV m) ≃ₗᵢ[ℝ] EucV (s + m)`. -/
def jointEquiv : WithLp 2 (EucV s × EucV m) ≃ₗᵢ[ℝ] EucV (s + m) where
  toFun p := jointVec p.ofLp.1 p.ofLp.2
  map_add' p q := by simp
  map_smul' c p := by simp
  invFun z := toLp 2 (jointFst z, jointSnd z)
  left_inv p := by apply ofLp_injective 2; ext <;> simp
  right_inv z := jointVec_jointFst_jointSnd z
  norm_map' p := by
    change ‖jointVec p.ofLp.1 p.ofLp.2‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_jointVec_sq,
      WithLp.prod_norm_sq_eq_of_L2]; rfl

@[local simp] theorem jointEquiv_apply (p : WithLp 2 (EucV s × EucV m)) :
    jointEquiv p = jointVec p.ofLp.1 p.ofLp.2 := by rfl

@[local simp] theorem jointEquiv_symm_apply (z : EucV (s + m)) :
    jointEquiv.symm z = toLp 2 (jointFst z, jointSnd z) := by rfl

theorem continuous_jointFst : Continuous (jointFst (s := s) (m := m)) := by
  rw [jointFst_def]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    (EuclideanSpace.proj (Fin.castAdd m i)).continuous)

theorem continuous_jointSnd : Continuous (jointSnd (s := s) (m := m)) := by
  rw [jointSnd_def]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    (EuclideanSpace.proj (Fin.natAdd s j)).continuous)

theorem continuous_jointVec : Continuous fun p : EucV s × EucV m ↦ jointVec p.1 p.2 :=
  jointEquiv.continuous.comp (WithLp.prod_continuous_toLp 2 (EucV s) (EucV m))

/-- Block Cartesian product `{z ∈ ℝ^(s + m) | jointFst z ∈ Θ ∧ jointSnd z ∈ ℳ}`. -/
def jointSet (Θ : Set (EucV s)) (ℳ : Set (EucV m)) : Set (EucV (s + m)) :=
  {z | jointFst z ∈ Θ ∧ jointSnd z ∈ ℳ}
theorem jointSet_def (Θ : Set (EucV s)) (ℳ : Set (EucV m)) :
    jointSet Θ ℳ = {z | jointFst z ∈ Θ ∧ jointSnd z ∈ ℳ} := by rfl
@[local simp] theorem mem_jointSet_iff {Θ : Set (EucV s)} {ℳ : Set (EucV m)}
    {z : EucV (s + m)} : z ∈ jointSet Θ ℳ ↔ jointFst z ∈ Θ ∧ jointSnd z ∈ ℳ := by rfl
@[local simp] theorem jointVec_mem_jointSet_iff {Θ : Set (EucV s)} {ℳ : Set (EucV m)}
    {u : EucV s} {v : EucV m} : jointVec u v ∈ jointSet Θ ℳ ↔ u ∈ Θ ∧ v ∈ ℳ := by simp
end JointVec
attribute [local simp] ofLp_jointVec jointFst_apply jointSnd_apply jointFst_jointVec
  jointSnd_jointVec jointVec_jointFst_jointSnd jointVec_zero jointVec_add jointVec_neg
  jointVec_sub jointVec_smul inner_jointVec norm_jointVec_sq jointEquiv_apply
  jointEquiv_symm_apply mem_jointSet_iff jointVec_mem_jointSet_iff

/-- Joint NDA proximal step over `jointSet Θ ℳ` decouples into independent `ndaStep` updates. -/
theorem coupledNDA_eq_prod_ndaStep {Θ : Set (EucV s)} {ℳ : Set (EucV m)}
    (hΘ_ne : Θ.Nonempty) (hΘ_cl : IsClosed Θ) (hΘ_cv : Convex ℝ Θ)
    (hℳ_ne : ℳ.Nonempty) (hℳ_cl : IsClosed ℳ) (hℳ_cv : Convex ℝ ℳ)
    (θ₀ S₁ : EucV s) (μ₀ S₂ : EucV m) :
    ndaStep (jointSet Θ ℳ) (jointVec θ₀ μ₀) (jointVec S₁ S₂) =
      jointVec (ndaStep Θ θ₀ S₁) (ndaStep ℳ μ₀ S₂) ∧
    IsMinOn (fun p : EucV s × EucV m ↦
      ⟪S₁, p.1⟫ + ⟪S₂, p.2⟫ + (1 / 2 : ℝ) * (‖p.1 - θ₀‖ ^ 2 + ‖p.2 - μ₀‖ ^ 2))
      (Θ ×ˢ ℳ) (ndaStep Θ θ₀ S₁, ndaStep ℳ μ₀ S₂) := by
  have hj_ne : (jointSet Θ ℳ).Nonempty := by
    rcases hΘ_ne with ⟨u, hu⟩; rcases hℳ_ne with ⟨v, hv⟩
    exact ⟨jointVec u v, by simp [hu, hv]⟩
  have hj_cl : IsClosed (jointSet Θ ℳ) :=
    (hΘ_cl.preimage continuous_jointFst).inter (hℳ_cl.preimage continuous_jointSnd)
  have hj_cv : Convex ℝ (jointSet Θ ℳ) := fun z₁ hz₁ z₂ hz₂ a c ha hc hac ↦ by
    rw [← jointVec_jointFst_jointSnd z₁, ← jointVec_jointFst_jointSnd z₂, ← jointVec_smul,
      ← jointVec_smul, ← jointVec_add]
    exact jointVec_mem_jointSet_iff.mpr ⟨hΘ_cv hz₁.1 hz₂.1 ha hc hac, hℳ_cv hz₁.2 hz₂.2 ha hc hac⟩
  refine ⟨?_, fun ⟨θ, μ⟩ ⟨hθ, hμ⟩ ↦ ?_⟩
  · symm; rw [eq_ndaStep_iff_inner_nonneg hj_ne hj_cl hj_cv]
    refine ⟨jointVec_mem_jointSet_iff.mpr ⟨ndaStep_mem hΘ_ne hΘ_cl hΘ_cv θ₀ S₁,
      ndaStep_mem hℳ_ne hℳ_cl hℳ_cv μ₀ S₂⟩, fun z hz ↦ ?_⟩
    rw [← jointVec_jointFst_jointSnd z, ← jointVec_sub, ← jointVec_add, ← jointVec_sub,
      inner_jointVec]
    exact add_nonneg (inner_ndaStep_nonneg hΘ_ne hΘ_cl hΘ_cv θ₀ S₁ hz.1)
      (inner_ndaStep_nonneg hℳ_ne hℳ_cl hℳ_cv μ₀ S₂ hz.2)
  · have h1 : ndaProxObj S₁ θ₀ (ndaStep Θ θ₀ S₁) ≤ ndaProxObj S₁ θ₀ θ :=
      isMinOn_ndaProxObj_ndaStep hΘ_ne hΘ_cl hΘ_cv θ₀ S₁ hθ
    have h2 : ndaProxObj S₂ μ₀ (ndaStep ℳ μ₀ S₂) ≤ ndaProxObj S₂ μ₀ μ :=
      isMinOn_ndaProxObj_ndaStep hℳ_ne hℳ_cl hℳ_cv μ₀ S₂ hμ
    simp only [ndaProxObj_apply] at h1 h2
    change ⟪S₁, ndaStep Θ θ₀ S₁⟫ + ⟪S₂, ndaStep ℳ μ₀ S₂⟫ +
        (1 / 2 : ℝ) * (‖ndaStep Θ θ₀ S₁ - θ₀‖ ^ 2 + ‖ndaStep ℳ μ₀ S₂ - μ₀‖ ^ 2) ≤
      ⟪S₁, θ⟫ + ⟪S₂, μ⟫ + (1 / 2 : ℝ) * (‖θ - θ₀‖ ^ 2 + ‖μ - μ₀‖ ^ 2)
    linarith

section CoupledNDA
variable {Ω : Type*} (A : Mat p s) (b : Fin p → ℝ) (C : Mat q m) (d : Fin q → ℝ)
  (G : EucV s → EucV r → EucV s) (ℓ : EucV r → EucV m → ℝ) (α_seq : ℕ → ℝ)
  (X_IS X_nom : ℕ → Ω → EucV r) (θ₀ : EucV s) (μ₀ : EucV m)

private noncomputable def coupledNDAState : ℕ → Ω → EucV s × EucV m × EucV s × EucV m
  | 0, _ => (θ₀, μ₀, 0, 0)
  | n + 1, ω =>
    let st := coupledNDAState n ω
    let Sθ := st.2.2.1 + α_seq n • paramISStochGrad G ℓ st.2.1 st.1 (X_IS n ω)
    let Sμ := st.2.2.2 + α_seq n • isVarStochGrad A b G ℓ st.1 st.2.1 (X_nom n ω)
    (ndaStep (polyhedron A b) θ₀ Sθ, ndaStep (polyhedron C d) μ₀ Sμ, Sθ, Sμ)

/-- Decision-parameter iterate `θ_n(ω)` of the coupled single-loop NDA algorithm. -/
noncomputable def coupledNDATheta (n : ℕ) (ω : Ω) : EucV s :=
  (coupledNDAState A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ n ω).1

/-- IS-parameter iterate `μ_n(ω)` of the coupled single-loop NDA algorithm. -/
noncomputable def coupledNDAMu (n : ℕ) (ω : Ω) : EucV m :=
  (coupledNDAState A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ n ω).2.1

/-- Importance-sampled gradient sequence `G_k(ω) = G_{μ_k}(θ_k, X_IS_k)` along coupled NDA. -/
noncomputable def coupledGSeq (k : ℕ) (ω : Ω) : EucV s :=
  paramISStochGrad G ℓ (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)
    (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) (X_IS k ω)

/-- Variance-gradient sequence `H_k(ω) = H(θ_k, μ_k, X_nom_k)` along coupled NDA. -/
noncomputable def coupledHSeq (k : ℕ) (ω : Ω) : EucV m :=
  isVarStochGrad A b G ℓ (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)
    (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) (X_nom k ω)

theorem coupledGSeq_def : coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ = fun k ω ↦
    paramISStochGrad G ℓ (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)
      (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) (X_IS k ω) := by rfl
theorem coupledHSeq_def : coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ = fun k ω ↦
    isVarStochGrad A b G ℓ (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)
      (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) (X_nom k ω) := by rfl

@[local simp] theorem coupledGSeq_apply (k : ℕ) (ω : Ω) :
    coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω =
      paramISStochGrad G ℓ (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)
        (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) (X_IS k ω) := by rfl

@[local simp] theorem coupledHSeq_apply (k : ℕ) (ω : Ω) :
    coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω =
      isVarStochGrad A b G ℓ (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)
        (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) (X_nom k ω) := by rfl

@[local simp] theorem coupledNDATheta_zero (ω : Ω) :
    coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ 0 ω = θ₀ := by rfl

@[local simp] theorem coupledNDAMu_zero (ω : Ω) :
    coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ 0 ω = μ₀ := by rfl

private lemma coupledNDAState_sums (n : ℕ) (ω : Ω) :
    (coupledNDAState A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ n ω).2.2.1 =
      ∑ k ∈ Finset.range n, α_seq k • coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω ∧
    (coupledNDAState A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ n ω).2.2.2 =
      ∑ k ∈ Finset.range n, α_seq k • coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω := by
  induction n with
  | zero => simp [coupledNDAState]
  | succ n ih =>
    exact ⟨by rw [Finset.sum_range_succ, ← ih.1]; rfl, by rw [Finset.sum_range_succ, ← ih.2]; rfl⟩

@[local simp] theorem coupledNDATheta_succ (n : ℕ) (ω : Ω) :
    coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ (n + 1) ω =
      ndaStep (polyhedron A b) θ₀ (∑ k ∈ Finset.range (n + 1),
        α_seq k • coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) := by
  change ndaStep (polyhedron A b) θ₀
    ((coupledNDAState A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ n ω).2.2.1 +
      α_seq n • coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ n ω) = _
  rw [(coupledNDAState_sums A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ n ω).1, Finset.sum_range_succ]

@[local simp] theorem coupledNDAMu_succ (n : ℕ) (ω : Ω) :
    coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ (n + 1) ω =
      ndaStep (polyhedron C d) μ₀ (∑ k ∈ Finset.range (n + 1),
        α_seq k • coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) := by
  change ndaStep (polyhedron C d) μ₀
    ((coupledNDAState A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ n ω).2.2.2 +
      α_seq n • coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ n ω) = _
  rw [(coupledNDAState_sums A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ n ω).2, Finset.sum_range_succ]

theorem coupledNDATheta_mem (hθ₀ : θ₀ ∈ polyhedron A b) (n : ℕ) (ω : Ω) :
    coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ n ω ∈ polyhedron A b := by
  cases n with
  | zero => exact hθ₀
  | succ m =>
    rw [coupledNDATheta_succ]
    exact ndaStep_mem ⟨θ₀, hθ₀⟩ (isClosed_polyhedron A b) (convex_polyhedron A b) θ₀ _

theorem coupledNDAMu_mem (hμ₀ : μ₀ ∈ polyhedron C d) (n : ℕ) (ω : Ω) :
    coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ n ω ∈ polyhedron C d := by
  cases n with
  | zero => exact hμ₀
  | succ m =>
    rw [coupledNDAMu_succ]
    exact ndaStep_mem ⟨μ₀, hμ₀⟩ (isClosed_polyhedron C d) (convex_polyhedron C d) μ₀ _
end CoupledNDA
attribute [local simp] coupledGSeq_apply coupledHSeq_apply coupledNDATheta_zero
  coupledNDAMu_zero coupledNDATheta_succ coupledNDAMu_succ

theorem jointVec_sum {ι : Type*} (S : Finset ι) (u : ι → EucV s) (v : ι → EucV m) :
    jointVec (∑ i ∈ S, u i) (∑ i ∈ S, v i) = ∑ i ∈ S, jointVec (u i) (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [Finset.sum_insert hi, ih]

theorem jointVec_coupledNDA_succ {Ω : Type*} (A : Mat p s) (b : Fin p → ℝ) (C : Mat q m)
    (d : Fin q → ℝ) (G : EucV s → EucV r → EucV s) (ℓ : EucV r → EucV m → ℝ) (α_seq : ℕ → ℝ)
    (X_IS X_nom : ℕ → Ω → EucV r) {θ₀ : EucV s} (hθ₀ : θ₀ ∈ polyhedron A b) {μ₀ : EucV m}
    (hμ₀ : μ₀ ∈ polyhedron C d) (n : ℕ) (ω : Ω) :
    jointVec (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ (n + 1) ω)
      (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ (n + 1) ω) =
      ndaStep (jointSet (polyhedron A b) (polyhedron C d)) (jointVec θ₀ μ₀)
        (∑ k ∈ Finset.range (n + 1), α_seq k •
          jointVec (coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)
            (coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)) := by
  rw [coupledNDATheta_succ, coupledNDAMu_succ,
    ← (coupledNDA_eq_prod_ndaStep ⟨θ₀, hθ₀⟩ (isClosed_polyhedron A b) (convex_polyhedron A b)
      ⟨μ₀, hμ₀⟩ (isClosed_polyhedron C d) (convex_polyhedron C d) θ₀ _ μ₀ _).1]
  congr 1; rw [jointVec_sum]; simp_rw [jointVec_smul]

private lemma measurable_indicator_gradient_ℓ {U_ℳ : Set (EucV m)} (hU_open : IsOpen U_ℳ)
    {ℓ : EucV r → EucV m → ℝ} (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hdiff : ∀ x, ∀ μ ∈ U_ℳ, DifferentiableAt ℝ (fun μ' ↦ ℓ x μ') μ) :
    Measurable (Set.indicator {p : EucV r × EucV m | p.2 ∈ U_ℳ}
      fun p ↦ gradient (fun μ' ↦ ℓ p.1 μ') p.2) := by
  let S : Set (EucV r × EucV m) := {p | p.2 ∈ U_ℳ}
  have hS : MeasurableSet S := (hU_open.preimage continuous_snd).measurableSet
  let e (i : Fin m) : EucV m := EuclideanSpace.single i 1
  let approx (k : ℕ) : EucV r × EucV m → EucV m :=
    Set.indicator S fun p ↦ ∑ i : Fin m,
      ((k + 1 : ℝ) * (ℓ p.1 (p.2 + (k + 1 : ℝ)⁻¹ • e i) - ℓ p.1 p.2)) • e i
  refine measurable_of_tendsto_metrizable (f := approx) (fun k ↦ ?_)
    (tendsto_pi_nhds.mpr fun p ↦ ?_)
  · refine Measurable.indicator (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) hS
    have h1 : Measurable fun p : EucV r × EucV m ↦ ℓ p.1 (p.2 + (k + 1 : ℝ)⁻¹ • e i) :=
      hℓ_meas.comp (measurable_fst.prodMk (measurable_snd.add_const _))
    exact (measurable_const.mul (h1.sub hℓ_meas)).smul_const (e i)
  · by_cases hp : p ∈ S
    · dsimp only [approx, S] at hp ⊢
      simp_rw [Set.indicator_of_mem hp]
      have hcoord (i : Fin m) : Tendsto
          (fun k : ℕ ↦ (k + 1 : ℝ) * (ℓ p.1 (p.2 + (k + 1 : ℝ)⁻¹ • e i) - ℓ p.1 p.2))
          atTop (𝓝 ⟪gradient (fun μ' ↦ ℓ p.1 μ') p.2, e i⟫) := by
        have hd := hasDerivAt_ray_of_hasGradientAt (hdiff p.1 p.2 hp).hasGradientAt (v := e i)
        have ht0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
            Eventually.of_forall fun k ↦ inv_pos.mpr (Nat.cast_add_one_pos k)⟩
        exact (hd.tendsto_slope_zero_right.comp ht0).congr fun k ↦ by simp [inv_inv]
      have hsum := tendsto_finsetSum Finset.univ fun (i : Fin m) _ ↦ (hcoord i).smul_const (e i)
      have h_basis : ∑ i : Fin m, ⟪gradient (fun μ' ↦ ℓ p.1 μ') p.2, e i⟫ • e i =
          gradient (fun μ' ↦ ℓ p.1 μ') p.2 := by
        set g := gradient (fun μ' ↦ ℓ p.1 μ') p.2
        ext j
        simp [e, EuclideanSpace.inner_single_right, Pi.single_apply]
      rwa [h_basis] at hsum
    · dsimp only [approx, S] at hp ⊢
      simp_rw [Set.indicator_of_notMem hp]
      exact tendsto_const_nhds

/-- Domain-restricted extension of `isVarStochGrad` equal to `isVarStochGrad` on `U_ℳ`
and `0` outside `U_ℳ`, ensuring global Borel measurability. -/
noncomputable def domISVarStochGrad (A : Mat p s) (b : Fin p → ℝ)
    (U_ℳ : Set (EucV m)) (G : EucV s → EucV r → EucV s) (ℓ : EucV r → EucV m → ℝ)
    (q : (EucV s × EucV m) × EucV r) : EucV m :=
  ‖activeProjector A b q.1.1 (G q.1.1 q.2)‖ ^ 2 •
    Set.indicator {p : EucV r × EucV m | p.2 ∈ U_ℳ}
      (fun p ↦ gradient (fun μ' ↦ ℓ p.1 μ') p.2) (q.2, q.1.2)

theorem domISVarStochGrad_def (A : Mat p s) (b : Fin p → ℝ) (U_ℳ : Set (EucV m))
    (G : EucV s → EucV r → EucV s) (ℓ : EucV r → EucV m → ℝ) :
    domISVarStochGrad A b U_ℳ G ℓ = fun q ↦
      ‖activeProjector A b q.1.1 (G q.1.1 q.2)‖ ^ 2 •
        Set.indicator {p : EucV r × EucV m | p.2 ∈ U_ℳ}
          (fun p ↦ gradient (fun μ' ↦ ℓ p.1 μ') p.2) (q.2, q.1.2) := by rfl

theorem domISVarStochGrad_eq_of_mem {A : Mat p s} {b : Fin p → ℝ} {U_ℳ : Set (EucV m)}
    {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ} {θ : EucV s} {μ : EucV m}
    (hμ : μ ∈ U_ℳ) (x : EucV r) :
    domISVarStochGrad A b U_ℳ G ℓ ((θ, μ), x) = isVarStochGrad A b G ℓ θ μ x := by
  simp [domISVarStochGrad, Set.indicator_of_mem (show (x, μ) ∈ {p : EucV r × EucV m | p.2 ∈ U_ℳ}
    from hμ)]

theorem measurable_domISVarStochGrad (A : Mat p s) (b : Fin p → ℝ) {U_ℳ : Set (EucV m)}
    (hU_open : IsOpen U_ℳ) {G : EucV s → EucV r → EucV s}
    (hG_meas : Measurable (Function.uncurry G))
    {ℓ : EucV r → EucV m → ℝ} (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hdiff : ∀ x, ∀ μ ∈ U_ℳ, DifferentiableAt ℝ (fun μ' ↦ ℓ x μ') μ) :
    Measurable (domISVarStochGrad A b U_ℳ G ℓ) := by
  have hp : Measurable fun q : (EucV s × EucV m) × EucV r ↦
      activeProjector A b q.1.1 (G q.1.1 q.2) :=
    measurable_activeProjector_apply A b (measurable_fst.comp measurable_fst)
      (hG_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact (hp.norm.pow_const 2).smul ((measurable_indicator_gradient_ℓ hU_open hℓ_meas hdiff).comp
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

theorem measurable_paramISStochGrad_uncurry {G : EucV s → EucV r → EucV s}
    (hG_meas : Measurable (Function.uncurry G)) {ℓ : EucV r → EucV m → ℝ}
    (hℓ_meas : Measurable (Function.uncurry ℓ)) :
    Measurable fun q : (EucV s × EucV m) × EucV r ↦ paramISStochGrad G ℓ q.1.2 q.1.1 q.2 := by
  simp_rw [paramISStochGrad_apply]
  exact (hℓ_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).smul
    (hG_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

private lemma stronglyMeasurable_pair_triple_comp {Ω α β γ δ : Type*}
    [mΩ' : MeasurableSpace Ω]
    [TopologicalSpace α] [TopologicalSpace.PseudoMetrizableSpace α]
    [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    [MeasurableSpace β] [BorelSpace β]
    [TopologicalSpace γ] [TopologicalSpace.PseudoMetrizableSpace γ]
    [MeasurableSpace γ] [BorelSpace γ]
    [TopologicalSpace δ] [TopologicalSpace.PseudoMetrizableSpace δ]
    [SecondCountableTopology δ] [MeasurableSpace δ] [BorelSpace δ]
    {Φ : (α × β) × γ → δ} (hΦ : Measurable Φ)
    {f : Ω → α} (hf : StronglyMeasurable f)
    {g : Ω → β} (hg : StronglyMeasurable g)
    {h : Ω → γ} (hh : StronglyMeasurable h) :
    StronglyMeasurable (fun ω ↦ Φ ((f ω, g ω), h ω)) :=
  (hΦ.comp ((hf.measurable.prodMk hg.measurable).prodMk hh.measurable)).stronglyMeasurable

/-- Strong adaptedness of `(coupledNDATheta, coupledNDAMu)` to `ℱ n` and `(coupledGSeq,
coupledHSeq)` to `ℱ (n + 1)`. -/
theorem stronglyMeasurable_coupledNDA {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (A : Mat p s) (b : Fin p → ℝ) (C : Mat q m) (d : Fin q → ℝ)
    {U_ℳ : Set (EucV m)} (hU_open : IsOpen U_ℳ) (hsub : polyhedron C d ⊆ U_ℳ)
    {G : EucV s → EucV r → EucV s} (hG_meas : Measurable (Function.uncurry G))
    {ℓ : EucV r → EucV m → ℝ} (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hdiff : ∀ x, ∀ μ ∈ U_ℳ, DifferentiableAt ℝ (fun μ' ↦ ℓ x μ') μ)
    (α_seq : ℕ → ℝ) {X_IS X_nom : ℕ → Ω → EucV r}
    (hX_IS : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X_IS k))
    (hX_nom : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X_nom k))
    (θ₀ : EucV s) {μ₀ : EucV m} (hμ₀ : μ₀ ∈ polyhedron C d) (n : ℕ) :
    StronglyMeasurable[ℱ n] (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ n) ∧
      StronglyMeasurable[ℱ n] (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ n) ∧
      StronglyMeasurable[ℱ (n + 1)] (coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ n) ∧
      StronglyMeasurable[ℱ (n + 1)] (coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ n) := by
  have hΦG := measurable_paramISStochGrad_uncurry (s := s) (r := r) (m := m) hG_meas hℓ_meas
  have hΦH := measurable_domISVarStochGrad A b hU_open hG_meas hℓ_meas hdiff
  have hGH_of {k : ℕ}
      (hθk : StronglyMeasurable[ℱ k] (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k))
      (hμk : StronglyMeasurable[ℱ k] (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k)) :
      StronglyMeasurable[ℱ (k + 1)] (coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k) ∧
        StronglyMeasurable[ℱ (k + 1)] (coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k) := by
    have hθk' := hθk.mono (ℱ.mono k.le_succ)
    have hμk' := hμk.mono (ℱ.mono k.le_succ)
    have hG : StronglyMeasurable[ℱ (k + 1)]
        (coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k) :=
      stronglyMeasurable_pair_triple_comp (mΩ' := ℱ (k + 1)) hΦG hθk' hμk' (hX_IS k)
    have hH_eq : coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k = fun ω ↦
        domISVarStochGrad A b U_ℳ G ℓ ((coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω,
          coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω), X_nom k ω) := by
      funext ω
      exact (domISVarStochGrad_eq_of_mem
        (hsub (coupledNDAMu_mem A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ hμ₀ k ω)) _).symm
    rw [hH_eq]
    exact ⟨hG, stronglyMeasurable_pair_triple_comp (mΩ' := ℱ (k + 1)) hΦH hθk' hμk' (hX_nom k)⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have hθ0 : StronglyMeasurable[ℱ 0]
          (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ 0) := stronglyMeasurable_const
      have hμ0 : StronglyMeasurable[ℱ 0]
          (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ 0) := stronglyMeasurable_const
      exact ⟨hθ0, hμ0, hGH_of hθ0 hμ0⟩
    | succ m =>
      have hsumG : ∀ s_fin : Finset ℕ, (∀ k ∈ s_fin, k < m + 1) →
          StronglyMeasurable[ℱ (m + 1)] (fun ω ↦ ∑ k ∈ s_fin,
            α_seq k • coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) := fun s_fin ↦ by
        classical
        induction s_fin using Finset.induction_on with
        | empty => intro _; simp [stronglyMeasurable_const]
        | insert k s_fin hk ihs =>
          intro hlt; simp_rw [Finset.sum_insert hk]
          have hk_lt := hlt k (Finset.mem_insert_self k s_fin)
          exact (((ih k hk_lt).2.2.1.mono (ℱ.mono hk_lt)).const_smul (α_seq k)).add
            (ihs fun j hj ↦ hlt j (Finset.mem_insert_of_mem hj))
      have hsumH : ∀ s_fin : Finset ℕ, (∀ k ∈ s_fin, k < m + 1) →
          StronglyMeasurable[ℱ (m + 1)] (fun ω ↦ ∑ k ∈ s_fin,
            α_seq k • coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) := fun s_fin ↦ by
        classical
        induction s_fin using Finset.induction_on with
        | empty => intro _; simp [stronglyMeasurable_const]
        | insert k s_fin hk ihs =>
          intro hlt; simp_rw [Finset.sum_insert hk]
          have hk_lt := hlt k (Finset.mem_insert_self k s_fin)
          exact (((ih k hk_lt).2.2.2.mono (ℱ.mono hk_lt)).const_smul (α_seq k)).add
            (ihs fun j hj ↦ hlt j (Finset.mem_insert_of_mem hj))
      have hθ_m1 : StronglyMeasurable[ℱ (m + 1)]
          (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ (m + 1)) := by
        rw [show coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ (m + 1) =
            fun ω ↦ ndaStep (polyhedron A b) θ₀ (∑ k ∈ Finset.range (m + 1),
              α_seq k • coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) by
          funext ω; exact coupledNDATheta_succ A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ m ω]
        exact (continuous_ndaStep (polyhedron A b) θ₀).comp_stronglyMeasurable
          (hsumG (Finset.range (m + 1)) fun k hk ↦ Finset.mem_range.mp hk)
      have hμ_m1 : StronglyMeasurable[ℱ (m + 1)]
          (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ (m + 1)) := by
        rw [show coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ (m + 1) =
            fun ω ↦ ndaStep (polyhedron C d) μ₀ (∑ k ∈ Finset.range (m + 1),
              α_seq k • coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) by
          funext ω; exact coupledNDAMu_succ A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ m ω]
        exact (continuous_ndaStep (polyhedron C d) μ₀).comp_stronglyMeasurable
          (hsumH (Finset.range (m + 1)) fun k hk ↦ Finset.mem_range.mp hk)
      exact ⟨hθ_m1, hμ_m1, hGH_of hθ_m1 hμ_m1⟩

end Papers.arxiv_2504_03560
