module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junru Zhou, Yicheng Wang, Pan Li,
   "Branching Strategies Based on Subgraph GNNs: A Study on Theoretical Promise versus Practical
   Reality", arXiv:2512.09355 (v1), https://arxiv.org/abs/2512.09355. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09355.AnchoredWLRealization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subgraph GNN Approximation, Bridging Refutations, and Main Theorem

This module formalizes Section 3 of Zhou, Wang, and Li (`arXiv:2512.09355v1`), including
counterexamples and source repairs:
1. `exists_affine_ray_relu_ann`: eventual affineness of any `IsReluMLP` function along rays.
2. `not_lemma_bridging_relu_mlp` & `lemma_bridging_finite_dataset`: disproof of unrestricted
   ReLU-MLP `lemma:bridging` and finite-dataset repair.
3. `not_thm_main_asymmetric_xStar`: disproof of `thm:main` for asymmetric LP selectors.
4. `thm_main` & `thm_main_nonvacuity_witness`: main approximation theorem via `minNormOptSol`
   and a nontrivial witness on `nonvacuityMILP`.

## Source correspondence

From `main.tex` (`arXiv:2512.09355v1`):
- `lemma:bridging` (`main.tex:331-353`): `not_lemma_bridging_relu_mlp`,
  `lemma_bridging_finite_dataset`.
- `thm:main` (`main.tex:321-327`): `not_thm_main_asymmetric_xStar`, `thm_main`,
  `thm_main_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2512_09355

open NeuralNetwork
open scoped Matrix

/-! ### Affine-Tail Property of ReLU MLPs -/

private lemma isReluMLP_comp {d₁ d₂ d₃ : ℕ}
    {g : (Fin d₂ → ℝ) → (Fin d₃ → ℝ)} {f : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)}
    (hg : IsReluMLP g) (hf : IsReluMLP f) :
    IsReluMLP (fun x ↦ g (f x)) := by
  rw [isReluMLP_def] at hg hf ⊢
  obtain ⟨Φg, hing, houtg, hg_eq⟩ := hg
  obtain ⟨Φf, hinf, houtf, hf_eq⟩ := hf
  have hcomp : Φg.inDim = Φf.outDim := hing.trans houtf.symm
  refine ⟨Φg.comp Φf hcomp, hinf, houtg, fun x ↦ ?_⟩
  rw [ANN.realizeAt_comp Φg Φf hcomp relu hinf houtf hing houtg x, ← hf_eq x, ← hg_eq (f x)]

private def appendConstLayer {d₁ d₂ : ℕ} (y : Fin d₂ → ℝ) : AffineLayer d₁ (d₁ + d₂) where
  weight := Matrix.of (Fin.addCases (fun i j ↦ if i = j then (1 : ℝ) else 0) (fun _ _ ↦ 0))
  bias := Fin.addCases (fun _ ↦ 0) y

private lemma eval_appendConstLayer {d₁ d₂ : ℕ} (y : Fin d₂ → ℝ) (x : Fin d₁ → ℝ) :
    (appendConstLayer y).eval x = Fin.append x y := by
  ext idx
  rw [AffineLayer.eval_def]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx <;>
    simp [appendConstLayer, Matrix.mulVec, dotProduct]

private lemma isReluMLP_single_layer {dIn dOut : ℕ} (L : AffineLayer dIn dOut)
    {fn : (Fin dIn → ℝ) → (Fin dOut → ℝ)} (h : ∀ x, fn x = L.eval x) :
    IsReluMLP fn := by
  rw [isReluMLP_def]
  refine ⟨⟨dIn, dOut, ANNChain.single L⟩, rfl, rfl, fun x ↦ ?_⟩
  rw [ANN.realizeAt_rfl, ANN.realize_mk, ANNChain.realize_single, h]

private lemma isReluMLP_append_const_right {d₁ d₂ dOut : ℕ}
    {fn : (Fin (d₁ + d₂) → ℝ) → (Fin dOut → ℝ)} (hfn : IsReluMLP fn) (y : Fin d₂ → ℝ) :
    IsReluMLP (fun x : Fin d₁ → ℝ ↦ fn (Fin.append x y)) :=
  isReluMLP_comp hfn (isReluMLP_single_layer (appendConstLayer y)
    fun x ↦ (eval_appendConstLayer y x).symm)

private lemma isReluMLP_append_zero_right {d₁ d₂ dOut : ℕ}
    {fn : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → (Fin dOut → ℝ)} (hfn : IsReluMLPTwo fn) :
    IsReluMLP (fun x : Fin d₁ → ℝ ↦ fn x 0) := by
  rw [isReluMLPTwo_iff] at hfn
  obtain ⟨Φ, hin, hout, hΦ⟩ := hfn
  have hbase : IsReluMLP (fun z : Fin (d₁ + d₂) → ℝ ↦ Φ.realizeAt relu hin hout z) :=
    (isReluMLP_def _).mpr ⟨Φ, hin, hout, fun _ ↦ rfl⟩
  exact (funext fun x ↦ hΦ x 0) ▸ isReluMLP_append_const_right hbase 0

private lemma isReluMLPThree_fix_right {d₁ d₂ d₃ dOut : ℕ}
    {fn : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → (Fin d₃ → ℝ) → (Fin dOut → ℝ)}
    (hfn : IsReluMLPThree fn) (y : Fin d₂ → ℝ) (w : Fin d₃ → ℝ) :
    IsReluMLP (fun x : Fin d₁ → ℝ ↦ fn x y w) := by
  rw [isReluMLPThree_iff] at hfn
  obtain ⟨Φ, hin, hout, hΦ⟩ := hfn
  have hbase : IsReluMLP (fun z : Fin (d₁ + (d₂ + d₃)) → ℝ ↦ Φ.realizeAt relu hin hout z) :=
    (isReluMLP_def _).mpr ⟨Φ, hin, hout, fun _ ↦ rfl⟩
  exact (funext fun x ↦ hΦ x y w) ▸ isReluMLP_append_const_right hbase (Fin.append y w)

private lemma exists_affine_ray_relu_scalar (u v : ℝ) :
    ∃ (K α β : ℝ), ∀ t : ℝ, K ≤ t → relu (t * u + v) = t * α + β := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · refine ⟨-v / u, 0, 0, fun t ht ↦ ?_⟩
    have hmul : t * u ≤ (-v / u) * u := mul_le_mul_of_nonpos_right ht hu.le
    have hcancel : (-v / u) * u = -v := div_mul_cancel₀ (-v) hu.ne
    rw [relu_eq_zero_of_nonpos (by linarith)]; ring
  · exact ⟨0, 0, relu v, fun _ _ ↦ by simp⟩
  · refine ⟨-v / u, u, v, fun t ht ↦ ?_⟩
    have hmul : (-v / u) * u ≤ t * u := mul_le_mul_of_nonneg_right ht hu.le
    have hcancel : (-v / u) * u = -v := div_mul_cancel₀ (-v) hu.ne'
    exact relu_eq_self_of_nonneg (by linarith)

private lemma exists_affine_ray_annChain :
    ∀ {m n : ℕ} (c : ANNChain m n) (a b : Fin m → ℝ),
      ∃ (K₀ : ℝ) (α β : Fin n → ℝ),
        ∀ t : ℝ, K₀ ≤ t → c.realize relu (t • a + b) = t • α + β
  | _, _, ANNChain.single L, a, b => by
    refine ⟨0, L.weight *ᵥ a, L.weight *ᵥ b + L.bias, fun t _ ↦ ?_⟩
    simp only [ANNChain.realize_single, AffineLayer.eval_def, Matrix.mulVec_add, Matrix.mulVec_smul]
    abel
  | _, _, ANNChain.cons head tail, a, b => by
    let u : Fin _ → ℝ := head.weight *ᵥ a
    let v : Fin _ → ℝ := head.weight *ᵥ b + head.bias
    have hhead : ∀ t : ℝ, head.eval (t • a + b) = t • u + v := fun t ↦ by
      simp only [u, v, AffineLayer.eval_def, Matrix.mulVec_add, Matrix.mulVec_smul]; abel
    choose Kvec α₁ β₁ hray using fun i ↦ exists_affine_ray_relu_scalar (u i) (v i)
    let K₁ : ℝ := ∑ j, max (Kvec j) 0
    obtain ⟨K₂, α, β, htail⟩ := exists_affine_ray_annChain tail α₁ β₁
    refine ⟨max K₁ K₂, α, β, fun t ht ↦ ?_⟩
    have hact : multidimAct relu (head.eval (t • a + b)) = t • α₁ + β₁ := by
      rw [hhead t]; ext i
      have hiK : Kvec i ≤ K₁ := (le_max_left (Kvec i) 0).trans
        (Finset.single_le_sum (fun j _ ↦ le_max_right (Kvec j) 0) (Finset.mem_univ i))
      exact hray i t (hiK.trans ((le_max_left K₁ K₂).trans ht))
    rw [ANNChain.realize_cons, hact]
    exact htail t ((le_max_right K₁ K₂).trans ht)

/-- Any ReLU-MLP realizable function is eventually affine along every ray `t ↦ t • a + b`. -/
theorem exists_affine_ray_relu_ann {dIn dOut : ℕ}
    {fn : (Fin dIn → ℝ) → (Fin dOut → ℝ)} (hfn : IsReluMLP fn) (a b : Fin dIn → ℝ) :
    ∃ (K₀ : ℝ) (α β : Fin dOut → ℝ), ∀ t : ℝ, K₀ ≤ t → fn (t • a + b) = t • α + β := by
  rw [isReluMLP_def] at hfn
  obtain ⟨⟨m, n, c⟩, hin, hout, hΦ⟩ := hfn
  obtain ⟨K₀, α', β', hchain⟩ := exists_affine_ray_annChain c (castVec hin a) (castVec hin b)
  refine ⟨K₀, castVec hout.symm α', castVec hout.symm β', fun t ht ↦ ?_⟩
  rw [hΦ (t • a + b), ANN.realizeAt_def, ANN.realize_mk, castVec_add, castVec_smul,
    hchain t ht, castVec_add, castVec_smul]

/-! ### Disproof of `lemma:bridging` for ReLU MLPs -/

private noncomputable def bridgingCounterMP :
    BipartiteMPNN 0 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1 where
  p0 := fun _ ↦ 0; q0 := fun z ↦ ![z 0]
  p := fun _ _ _ ↦ 0; q := fun _ _ _ ↦ 0; f := fun _ _ _ ↦ 0; g := fun _ _ _ ↦ 0
  r := fun _ sum_t _ ↦ sum_t

private noncomputable def bridgingCounterNet' :
    ModifiedSubgraphGNN 0 0 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1 where
  mp := bridgingCounterMP; p0 := fun _ _ ↦ 0
  q0 := fun F_j yTilde _ ↦ ![relu (F_j 0 - yTilde 0)]
  p := fun _ _ _ ↦ 0; q := fun _ _ _ ↦ 0; f := fun _ _ _ ↦ 0; g := fun _ _ _ ↦ 0
  r := fun _ sum_t ↦ sum_t

private lemma bridgingCounterMP_isMLP : bridgingCounterMP.IsMLP := by
  rw [BipartiteMPNN.isMLP_def]
  refine ⟨?_, ?_, fun l hl ↦ absurd hl (Nat.not_lt_zero l),
    fun l hl ↦ absurd hl (Nat.not_lt_zero l), fun l hl ↦ absurd hl (Nat.not_lt_zero l),
    fun l hl ↦ absurd hl (Nat.not_lt_zero l), ?_⟩
  · exact isReluMLP_single_layer ⟨0, 0⟩ fun x ↦ by
      rw [AffineLayer.eval_def]; ext i; fin_cases i; simp [bridgingCounterMP]
  · let W : Matrix (Fin 1) (Fin 6) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    exact isReluMLP_single_layer ⟨W, 0⟩ fun z ↦ by
      rw [AffineLayer.eval_def]; ext i; fin_cases i
      simp [bridgingCounterMP, Matrix.mulVec, dotProduct, W]
  · rw [isReluMLPThree_iff]
    let W : Matrix (Fin 1) (Fin (1 + (1 + 1))) ℝ := Matrix.of fun _ idx ↦ if idx = 1 then 1 else 0
    refine ⟨⟨_, _, ANNChain.single ⟨W, 0⟩⟩, rfl, rfl, fun a b c ↦ ?_⟩
    rw [ANN.realizeAt_rfl, ANN.realize_mk, ANNChain.realize_single, AffineLayer.eval_def]
    ext i; fin_cases i; simp [bridgingCounterMP, Matrix.mulVec, dotProduct, W]; rfl

private lemma bridgingCounterNet'_isMLP : bridgingCounterNet'.IsMLP := by
  rw [ModifiedSubgraphGNN.isMLP_def]
  refine ⟨bridgingCounterMP_isMLP, ?_, ?_, fun l hl ↦ absurd hl (Nat.not_lt_zero l),
    fun l hl ↦ absurd hl (Nat.not_lt_zero l), fun l hl ↦ absurd hl (Nat.not_lt_zero l),
    fun l hl ↦ absurd hl (Nat.not_lt_zero l), ?_⟩
  · rw [isReluMLPTwo_iff]
    refine ⟨⟨_, _, ANNChain.single ⟨0, 0⟩⟩, rfl, rfl, fun a b ↦ ?_⟩
    rw [ANN.realizeAt_rfl, ANN.realize_mk, ANNChain.realize_single, AffineLayer.eval_def]
    ext i; fin_cases i; simp [bridgingCounterNet']
  · rw [isReluMLPThree_iff]
    let W₁ : Matrix (Fin 1) (Fin (6 + (1 + 1))) ℝ :=
      Matrix.of fun _ idx ↦ if idx.1 = 0 then 1 else if idx.1 = 6 then -1 else 0
    refine ⟨⟨_, _, ANNChain.cons ⟨W₁, 0⟩ (ANNChain.single ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩)⟩,
      rfl, rfl, fun F_j yTilde w ↦ ?_⟩
    rw [ANN.realizeAt_rfl, ANN.realize_mk, ANNChain.realize_cons, ANNChain.realize_single,
      AffineLayer.eval_def, AffineLayer.eval_def]
    have hmul : (W₁ *ᵥ Fin.append F_j (Fin.append yTilde w)) 0 = F_j 0 - yTilde 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_add]
      simp [W₁, Fin.sum_univ_six]; ring
    ext i; fin_cases i; simp [bridgingCounterNet', multidimAct_apply, hmul]
  · rw [isReluMLPTwo_iff]
    let W : Matrix (Fin 1) (Fin (1 + 1)) ℝ := Matrix.of fun _ idx ↦ if idx = 1 then 1 else 0
    refine ⟨⟨_, _, ANNChain.single ⟨W, 0⟩⟩, rfl, rfl, fun a b ↦ ?_⟩
    rw [ANN.realizeAt_rfl, ANN.realize_mk, ANNChain.realize_single, AffineLayer.eval_def]
    ext i; fin_cases i; simp [bridgingCounterNet', Matrix.mulVec, dotProduct, W]; rfl

private lemma bridgingCounterNet'_eval {m n : ℕ} (P : StandardMILP m n) (jAnchor : Fin n) :
    bridgingCounterNet'.eval P jAnchor 0 = ∑ j : Fin n, relu (P.c j - ∑ k : Fin n, P.c k) := by
  have hmp : bridgingCounterMP.eval P jAnchor = fun _ ↦ ∑ k : Fin n, P.c k := by
    rw [BipartiteMPNN.eval_def, BipartiteMPNN.layerStates_zero]
    ext i; fin_cases i; simp [bridgingCounterMP, varFeatureVec_def, varFeatureEncode_apply_zero]
  rw [ModifiedSubgraphGNN.eval_def, ModifiedSubgraphGNN.layerStates_zero]
  dsimp only [bridgingCounterNet']; rw [hmp]
  simp [Finset.sum_apply, varFeatureVec_def, varFeatureEncode_apply_zero]

private noncomputable def mkRayMILP (cvec : Fin 4 → ℝ) : StandardMILP 0 4 where
  c := cvec; A := 0; b := 0
  l := fun _ ↦ ((0 : ℝ) : WithBot ℝ); u := fun _ ↦ ((1 : ℝ) : WithTop ℝ)
  r := 4; hr := le_rfl

/-- Disproof of `lemma:bridging` for ReLU-MLP networks: there exists a ReLU
`ModifiedSubgraphGNN` whose outputs cannot be matched on all MILPs by any ReLU
`BipartiteSubgraphGNN`. -/
theorem not_lemma_bridging_relu_mlp :
    ∃ (L₁ L₂ : ℕ) (dV₁ dW₁ mV₁ mW₁ : ℕ → ℕ) (dMid : ℕ) (dV₂ dW₂ mV₂ mW₂ : ℕ → ℕ)
      (net' : ModifiedSubgraphGNN L₁ L₂ dV₁ dW₁ mV₁ mW₁ dMid dV₂ dW₂ mV₂ mW₂ 1),
      net'.IsMLP ∧
        ∀ (L : ℕ) (dV dW mV mW : ℕ → ℕ)
          (net : BipartiteSubgraphGNN L dV dW mV mW 1),
          net.IsMLP →
            ∃ (m n : ℕ) (P : StandardMILP m n) (jAnchor : Fin n),
              net.eval P jAnchor ≠ net'.eval P jAnchor := by
  refine ⟨0, 0, (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1), 1,
    (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1), bridgingCounterNet',
    bridgingCounterNet'_isMLP, fun L dV dW mV mW net hnet ↦ ?_⟩
  rw [BipartiteSubgraphGNN.isMLP_def] at hnet
  obtain ⟨_, hq0, _, hq, _, _, _⟩ := hnet
  let vAnc : Fin 6 → ℝ := varFeatureEncode 0 ((0 : ℝ) : WithBot ℝ) ((1 : ℝ) : WithTop ℝ) true
  let Ψ : (l : ℕ) → (Fin 6 → ℝ) → (Fin (dW l) → ℝ) :=
    Nat.rec (fun x ↦ net.q0 x vAnc (boolToVec false)) (fun l prev x ↦ net.q l (prev x) 0)
  have hΨ_mlp : ∀ l ≤ L, IsReluMLP (Ψ l) := by
    intro l; induction l with
    | zero => intro _; exact isReluMLPThree_fix_right hq0 vAnc (boolToVec false)
    | succ l ih =>
      intro hl
      exact isReluMLP_comp (isReluMLP_append_zero_right (hq l (Nat.lt_of_succ_le hl)))
        (ih (Nat.le_of_succ_le hl))
  have hstates : ∀ (l : ℕ) (cvec : Fin 4 → ℝ), cvec 0 = 0 →
      (net.layerStates (mkRayMILP cvec) 0 l).2 0 = (net.layerStates (mkRayMILP 0) 0 l).2 0 ∧
      ∀ j : Fin 4, j ≠ 0 →
        (net.layerStates (mkRayMILP cvec) 0 l).2 j = Ψ l (varFeatureVec (mkRayMILP cvec) j) := by
    intro l cvec hc0; induction l with
    | zero =>
      have hv0 : varFeatureVec (mkRayMILP cvec) 0 = vAnc := by
        rw [varFeatureVec_def]; simp [mkRayMILP, hc0, vAnc]
      have hv00 : varFeatureVec (mkRayMILP 0) 0 = vAnc := by
        rw [varFeatureVec_def]; simp [mkRayMILP, vAnc]
      exact ⟨by simp [BipartiteSubgraphGNN.layerStates_zero, hv0, hv00], fun j hj ↦ by
        simp [BipartiteSubgraphGNN.layerStates_zero, Ψ, hv0, hj]⟩
    | succ l ih =>
      have hcons_empty : ∀ (Q : StandardMILP 0 4) (j : Fin 4), Q.consNeighbors j = ∅ :=
        fun Q j ↦ Finset.eq_empty_of_forall_notMem fun i _ ↦ Fin.elim0 i
      exact ⟨by simp [BipartiteSubgraphGNN.layerStates_succ, hcons_empty, ih.1], fun j hj ↦ by
        simp [BipartiteSubgraphGNN.layerStates_succ, hcons_empty, ih.2 j hj, Ψ]⟩
  let e₀ : Fin 6 → ℝ := Pi.single 0 1
  have hvar_ray : ∀ (cvec : Fin 4 → ℝ) (j : Fin 4),
      varFeatureVec (mkRayMILP cvec) j = cvec j • e₀ + vAnc := by
    intro cvec j; rw [varFeatureVec_def]; ext k
    fin_cases k <;> simp [mkRayMILP, e₀, vAnc, varFeatureEncode_apply_zero,
      varFeatureEncode_apply_one, varFeatureEncode_apply_two, varFeatureEncode_apply_three,
      varFeatureEncode_apply_four, varFeatureEncode_apply_five]
  obtain ⟨K₀, α, β, hray⟩ := exists_affine_ray_relu_ann (hΨ_mlp L le_rfl) e₀ vAnc
  let K : ℝ := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right K₀ 1
  have hK0 : K₀ ≤ K := le_max_left K₀ 1
  let c₁ : Fin 4 → ℝ := ![0, 5 * K, 5 * K, -6 * K]
  let c₂ : Fin 4 → ℝ := ![0, 8 * K, 2 * K, -6 * K]
  let P₁ := mkRayMILP c₁
  let P₂ := mkRayMILP c₂
  obtain ⟨h1_0, h1_j⟩ := hstates L c₁ rfl
  obtain ⟨h2_0, h2_j⟩ := hstates L c₂ rfl
  have heval_eq : net.eval P₁ 0 = net.eval P₂ 0 := by
    have hsum2 : ∑ j : Fin 4, (net.layerStates P₁ 0 L).2 j =
        ∑ j : Fin 4, (net.layerStates P₂ 0 L).2 j := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four, h1_0, h2_0,
        h1_j 1 (by decide), h1_j 2 (by decide), h1_j 3 (by decide),
        h2_j 1 (by decide), h2_j 2 (by decide), h2_j 3 (by decide),
        hvar_ray c₁ 1, hvar_ray c₁ 2, hvar_ray c₁ 3,
        hvar_ray c₂ 1, hvar_ray c₂ 2, hvar_ray c₂ 3,
        show c₁ 1 = 5 * K from rfl, show c₁ 2 = 5 * K from rfl, show c₁ 3 = -6 * K from rfl,
        show c₂ 1 = 8 * K from rfl, show c₂ 2 = 2 * K from rfl, show c₂ 3 = -6 * K from rfl,
        hray (5 * K) (by linarith), hray (8 * K) (by linarith), hray (2 * K) (by linarith)]
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [BipartiteSubgraphGNN.eval_def, BipartiteSubgraphGNN.eval_def]
    dsimp only; rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty, hsum2]
  have hP1' : bridgingCounterNet'.eval P₁ 0 0 = 2 * K := by
    rw [bridgingCounterNet'_eval, Fin.sum_univ_four]
    have hsum : ∑ k : Fin 4, P₁.c k = 4 * K := by
      rw [Fin.sum_univ_four]; simp only [P₁, mkRayMILP, c₁]; norm_num; ring
    simp_rw [hsum, show P₁.c 0 = 0 from rfl, show P₁.c 1 = 5 * K from rfl,
      show P₁.c 2 = 5 * K from rfl, show P₁.c 3 = -6 * K from rfl]
    rw [relu_eq_zero_of_nonpos (by linarith), relu_eq_self_of_nonneg (by linarith),
      relu_eq_zero_of_nonpos (by linarith)]; ring
  have hP2' : bridgingCounterNet'.eval P₂ 0 0 = 4 * K := by
    rw [bridgingCounterNet'_eval, Fin.sum_univ_four]
    have hsum : ∑ k : Fin 4, P₂.c k = 4 * K := by
      rw [Fin.sum_univ_four]; simp only [P₂, mkRayMILP, c₂]; norm_num; ring
    simp_rw [hsum, show P₂.c 0 = 0 from rfl, show P₂.c 1 = 8 * K from rfl,
      show P₂.c 2 = 2 * K from rfl, show P₂.c 3 = -6 * K from rfl]
    rw [relu_eq_zero_of_nonpos (by linarith), relu_eq_self_of_nonneg (by linarith),
      relu_eq_zero_of_nonpos (by linarith), relu_eq_zero_of_nonpos (by linarith)]; ring
  by_cases h : net.eval P₁ 0 = bridgingCounterNet'.eval P₁ 0
  · refine ⟨0, 4, P₂, 0, fun heq2 ↦ ?_⟩
    have h0eq := congrFun (h.symm.trans (heval_eq.trans heq2)) 0
    rw [hP1', hP2'] at h0eq; linarith
  · exact ⟨0, 4, P₁, 0, h⟩

/-! ### Finite-Dataset Repair of `lemma:bridging` -/

/-- Finite-dataset repair of `lemma:bridging`: on any finite MILP dataset `D`, every
`ModifiedSubgraphGNN` is matched identically by a 1D-hidden-dimension ReLU
`BipartiteSubgraphGNN`. -/
theorem lemma_bridging_finite_dataset
    (D : Finset (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2))
    {L₁ L₂ : ℕ} {dV₁ dW₁ mV₁ mW₁ : ℕ → ℕ} {dMid : ℕ}
    {dV₂ dW₂ mV₂ mW₂ : ℕ → ℕ} {dOut : ℕ}
    (net' : ModifiedSubgraphGNN L₁ L₂ dV₁ dW₁ mV₁ mW₁ dMid dV₂ dW₂ mV₂ mW₂ dOut) :
    ∃ (L : ℕ) (net : BipartiteSubgraphGNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) dOut),
      net.IsMLP ∧ ∀ x ∈ D, ∀ jAnchor : Fin x.1.2, net.eval x.2 jAnchor = net'.eval x.2 jAnchor :=
  ⟨max L₁ L₂, exists_relu_subgraphGNN_realizing_anchoredWL D (max L₁ L₂) dOut
    (fun P j ↦ net'.eval P j) fun _ _ _ _ _ _ hc hv ↦
      modifiedSubgraphGNN_eval_eq_of_anchoredWL_eq net' hc hv⟩

/-! ### Branch-LP Optimality Helpers & Asymmetric LP Disproof of `thm:main` -/

private lemma lpOptVal_upBranch_eq {m : ℕ} {P : StandardMILP m 2} {j : Fin 2} {v val : ℝ}
    {x : Fin 2 → ℝ} (hx : P.IsLPFeasible x) (hb : ((⌈v⌉ : ℤ) : ℝ) ≤ x j)
    (hmin : ∀ x', P.IsLPFeasible x' → ((⌈v⌉ : ℤ) : ℝ) ≤ x' j → P.c ⬝ᵥ x ≤ P.c ⬝ᵥ x')
    (hval : P.c ⬝ᵥ x = val) :
    (P.upBranchLP j v).lpOptVal = (val : EReal) := by
  have hopt : (P.upBranchLP j v).IsLPOptimal x := by
    rw [StandardMILP.isLPOptimal_def, ← StandardMILP.mem_lpFeasibleSet_iff,
      StandardMILP.mem_lpFeasibleSet_upBranchLP_iff, StandardMILP.upBranchLP_c]
    refine ⟨⟨hx, hb⟩, fun x' hx' ↦ ?_⟩
    rw [← StandardMILP.mem_lpFeasibleSet_iff, StandardMILP.mem_lpFeasibleSet_upBranchLP_iff] at hx'
    exact hmin x' hx'.1 hx'.2
  simpa [StandardMILP.upBranchLP_c, hval] using StandardMILP.lpOptVal_eq_coe_of_isLPOptimal hopt

private lemma lpOptVal_downBranch_eq {m : ℕ} {P : StandardMILP m 2} {j : Fin 2} {v val : ℝ}
    {x : Fin 2 → ℝ} (hx : P.IsLPFeasible x) (hb : x j ≤ ((⌊v⌋ : ℤ) : ℝ))
    (hmin : ∀ x', P.IsLPFeasible x' → x' j ≤ ((⌊v⌋ : ℤ) : ℝ) → P.c ⬝ᵥ x ≤ P.c ⬝ᵥ x')
    (hval : P.c ⬝ᵥ x = val) :
    (P.downBranchLP j v).lpOptVal = (val : EReal) := by
  have hopt : (P.downBranchLP j v).IsLPOptimal x := by
    rw [StandardMILP.isLPOptimal_def, ← StandardMILP.mem_lpFeasibleSet_iff,
      StandardMILP.mem_lpFeasibleSet_downBranchLP_iff, StandardMILP.downBranchLP_c]
    refine ⟨⟨hx, hb⟩, fun x' hx' ↦ ?_⟩
    rw [← StandardMILP.mem_lpFeasibleSet_iff,
      StandardMILP.mem_lpFeasibleSet_downBranchLP_iff] at hx'
    exact hmin x' hx'.1 hx'.2
  simpa [StandardMILP.downBranchLP_c, hval] using StandardMILP.lpOptVal_eq_coe_of_isLPOptimal hopt

/-- Symmetric 2-variable, 1-constraint MILP witnessing non-identifiability under arbitrary LP
optimal solution choices. -/
noncomputable def asymmetricXStarMILP : StandardMILP 1 2 where
  c := ![1, 1]; A := ![![-1, -1]]; b := ![-3 / 2]
  l := fun _ ↦ ((0 : ℝ) : WithBot ℝ); u := fun _ ↦ ((3 : ℝ) : WithTop ℝ)
  r := 2; hr := le_rfl

lemma asymmetricXStarMILP_def :
    asymmetricXStarMILP =
      { c := ![1, 1], A := ![![-1, -1]], b := ![-3 / 2],
        l := fun _ ↦ ((0 : ℝ) : WithBot ℝ), u := fun _ ↦ ((3 : ℝ) : WithTop ℝ),
        r := 2, hr := le_rfl } := by unfold asymmetricXStarMILP; rfl

/-- Asymmetric LP optimal solution `(1/4, 5/4)` for `asymmetricXStarMILP`. -/
noncomputable def asymmetricXStar : Fin 2 → ℝ := ![1 / 4, 5 / 4]

lemma asymmetricXStar_def : asymmetricXStar = ![1 / 4, 5 / 4] := by unfold asymmetricXStar; rfl

private lemma asymmetricXStarMILP_isLPFeasible_iff (x : Fin 2 → ℝ) :
    asymmetricXStarMILP.IsLPFeasible x ↔
      3 / 2 ≤ x 0 + x 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 3 ∧ 0 ≤ x 1 ∧ x 1 ≤ 3 := by
  rw [StandardMILP.isLPFeasible_iff, asymmetricXStarMILP_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.le_def, Fin.forall_fin_two,
    Fin.forall_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, WithBot.coe_le_coe,
    WithTop.coe_le_coe, neg_mul, one_mul]
  exact ⟨fun ⟨hA, h0, h1⟩ ↦ ⟨by linarith, h0.1, h0.2, h1.1, h1.2⟩,
    fun ⟨hsum, h0l, h0u, h1l, h1u⟩ ↦ ⟨by linarith, ⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩⟩

private lemma asymmetricXStarMILP_dot (x : Fin 2 → ℝ) :
    asymmetricXStarMILP.c ⬝ᵥ x = x 0 + x 1 := by
  simp [asymmetricXStarMILP_def, dotProduct, Fin.sum_univ_two]

lemma asymmetricXStarMILP_isLPOptimal : asymmetricXStarMILP.IsLPOptimal asymmetricXStar := by
  rw [StandardMILP.isLPOptimal_def]
  refine ⟨(asymmetricXStarMILP_isLPFeasible_iff _).mpr ?_, fun x' hx' ↦ ?_⟩
  · rw [asymmetricXStar_def]; norm_num
  · obtain ⟨hsum, _⟩ := (asymmetricXStarMILP_isLPFeasible_iff x').mp hx'
    rw [asymmetricXStarMILP_dot, asymmetricXStarMILP_dot, asymmetricXStar_def]; norm_num; linarith

lemma asymmetricXStarMILP_lpOptVal :
    asymmetricXStarMILP.lpOptVal = ((3 / 2 : ℝ) : EReal) := by
  have h := StandardMILP.lpOptVal_eq_coe_of_isLPOptimal asymmetricXStarMILP_isLPOptimal
  have hc : asymmetricXStarMILP.c ⬝ᵥ asymmetricXStar = 3 / 2 := by
    rw [asymmetricXStarMILP_dot, asymmetricXStar_def]; norm_num
  rwa [hc] at h

private lemma asymmetricXStarMILP_up0_lpOptVal :
    (asymmetricXStarMILP.upBranchLP 0 (asymmetricXStar 0)).lpOptVal = ((3 / 2 : ℝ) : EReal) := by
  have hceil : ⌈(1 / 4 : ℝ)⌉ = 1 := Int.ceil_eq_iff.mpr (by norm_num)
  refine lpOptVal_upBranch_eq (x := ![1, 1 / 2])
    ((asymmetricXStarMILP_isLPFeasible_iff _).mpr (by norm_num))
    (by simp only [asymmetricXStar_def, Matrix.cons_val_zero]; rw [hceil]; norm_num)
    (fun x' hx' _ ↦ ?_) (by rw [asymmetricXStarMILP_dot]; norm_num)
  obtain ⟨hsum, _⟩ := (asymmetricXStarMILP_isLPFeasible_iff x').mp hx'
  rw [asymmetricXStarMILP_dot, asymmetricXStarMILP_dot]; norm_num; linarith

private lemma asymmetricXStarMILP_down0_lpOptVal :
    (asymmetricXStarMILP.downBranchLP 0 (asymmetricXStar 0)).lpOptVal = ((3 / 2 : ℝ) : EReal) := by
  have hfloor : ⌊(1 / 4 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
  refine lpOptVal_downBranch_eq (x := ![0, 3 / 2])
    ((asymmetricXStarMILP_isLPFeasible_iff _).mpr (by norm_num))
    (by simp only [asymmetricXStar_def, Matrix.cons_val_zero]; rw [hfloor]; norm_num)
    (fun x' hx' _ ↦ ?_) (by rw [asymmetricXStarMILP_dot]; norm_num)
  obtain ⟨hsum, _⟩ := (asymmetricXStarMILP_isLPFeasible_iff x').mp hx'
  rw [asymmetricXStarMILP_dot, asymmetricXStarMILP_dot]; norm_num; linarith

private lemma asymmetricXStarMILP_up1_lpOptVal :
    (asymmetricXStarMILP.upBranchLP 1 (asymmetricXStar 1)).lpOptVal = ((2 : ℝ) : EReal) := by
  have hceil : ⌈(5 / 4 : ℝ)⌉ = 2 := Int.ceil_eq_iff.mpr (by norm_num)
  refine lpOptVal_upBranch_eq (x := ![0, 2])
    ((asymmetricXStarMILP_isLPFeasible_iff _).mpr (by norm_num))
    (by simp only [asymmetricXStar_def, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hceil]; norm_num)
    (fun x' hx' hb ↦ ?_) (by rw [asymmetricXStarMILP_dot]; norm_num)
  obtain ⟨_, h0l, _⟩ := (asymmetricXStarMILP_isLPFeasible_iff x').mp hx'
  simp only [asymmetricXStar_def, Matrix.cons_val_one, Matrix.cons_val_zero] at hb
  rw [hceil] at hb; rw [asymmetricXStarMILP_dot, asymmetricXStarMILP_dot]
  norm_num at hb ⊢; linarith

private lemma asymmetricXStarMILP_down1_lpOptVal :
    (asymmetricXStarMILP.downBranchLP 1 (asymmetricXStar 1)).lpOptVal = ((3 / 2 : ℝ) : EReal) := by
  have hfloor : ⌊(5 / 4 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num)
  refine lpOptVal_downBranch_eq (x := ![1 / 2, 1])
    ((asymmetricXStarMILP_isLPFeasible_iff _).mpr (by norm_num))
    (by simp only [asymmetricXStar_def, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hfloor]; norm_num)
    (fun x' hx' _ ↦ ?_) (by rw [asymmetricXStarMILP_dot]; norm_num)
  obtain ⟨hsum, _⟩ := (asymmetricXStarMILP_isLPFeasible_iff x').mp hx'
  rw [asymmetricXStarMILP_dot, asymmetricXStarMILP_dot]; norm_num; linarith

lemma asymmetricXStarMILP_sbScore_zero :
    asymmetricXStarMILP.sbScore (sbWeightedMinMaxScore (1 / 2)) asymmetricXStar 0 = 0 := by
  simp only [StandardMILP.sbScore_def, StandardMILP.sbGainPlus_def, StandardMILP.sbGainMinus_def,
    asymmetricXStarMILP_lpOptVal, asymmetricXStarMILP_up0_lpOptVal,
    asymmetricXStarMILP_down0_lpOptVal, EReal.toReal_coe, sbWeightedMinMaxScore_def]; norm_num

lemma asymmetricXStarMILP_sbScore_one :
    asymmetricXStarMILP.sbScore (sbWeightedMinMaxScore (1 / 2)) asymmetricXStar 1 = 1 / 4 := by
  simp only [StandardMILP.sbScore_def, StandardMILP.sbGainPlus_def, StandardMILP.sbGainMinus_def,
    asymmetricXStarMILP_lpOptVal, asymmetricXStarMILP_up1_lpOptVal,
    asymmetricXStarMILP_down1_lpOptVal, EReal.toReal_coe, sbWeightedMinMaxScore_def]; norm_num

lemma bipartiteSubgraphGNN_eval_asymmetricXStarMILP {L : ℕ} {dV dW mV mW : ℕ → ℕ} {dOut : ℕ}
    (net : BipartiteSubgraphGNN L dV dW mV mW dOut) :
    net.eval asymmetricXStarMILP 0 = net.eval asymmetricXStarMILP 1 := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hvar : ∀ j : Fin 2, varFeatureVec asymmetricXStarMILP (σ j) =
      varFeatureVec asymmetricXStarMILP j := fun j ↦ by
    fin_cases j <;> simp [σ, varFeatureVec_eq_iff, asymmetricXStarMILP_def]
  have hvar01 : varFeatureVec asymmetricXStarMILP 0 = varFeatureVec asymmetricXStarMILP 1 := by
    simpa [σ] using hvar 1
  have hA : ∀ (i : Fin 1) (j : Fin 2), asymmetricXStarMILP.A i (σ j) =
      asymmetricXStarMILP.A i j := fun i j ↦ by
    fin_cases i; fin_cases j <;> simp [σ, asymmetricXStarMILP_def]
  have hvn : ∀ i : Fin 1, asymmetricXStarMILP.varNeighbors i = Finset.univ := fun i ↦ by
    ext j; fin_cases i; fin_cases j <;> simp [asymmetricXStarMILP_def]
  have hcn : ∀ j : Fin 2, asymmetricXStarMILP.consNeighbors j = Finset.univ := fun j ↦ by
    ext i; fin_cases i; fin_cases j <;> simp [asymmetricXStarMILP_def]
  have hstates : ∀ l : ℕ,
      (∀ i : Fin 1, (net.layerStates asymmetricXStarMILP 0 l).1 i =
        (net.layerStates asymmetricXStarMILP 1 l).1 i) ∧
      (∀ j : Fin 2, (net.layerStates asymmetricXStarMILP 0 l).2 j =
        (net.layerStates asymmetricXStarMILP 1 l).2 (σ j)) := by
    intro l; induction l with
    | zero =>
      refine ⟨fun i ↦ by simp [BipartiteSubgraphGNN.layerStates_zero, hvar01], fun j ↦ ?_⟩
      have hdec : decide (σ j = 1) = decide (j = 0) := by fin_cases j <;> rfl
      simp [BipartiteSubgraphGNN.layerStates_zero, hvar j, hvar01, hdec]
    | succ l ih =>
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hsum : (∑ j ∈ asymmetricXStarMILP.varNeighbors i,
            net.f l ((net.layerStates asymmetricXStarMILP 0 l).2 j)
              (asymmetricXStarMILP.A i j)) =
            ∑ j ∈ asymmetricXStarMILP.varNeighbors i,
              net.f l ((net.layerStates asymmetricXStarMILP 1 l).2 j)
                (asymmetricXStarMILP.A i j) := by
          rw [hvn i]
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (Equiv.sum_comp σ fun j ↦
            net.f l ((net.layerStates asymmetricXStarMILP 1 l).2 j) (asymmetricXStarMILP.A i j))
          rw [ih.2 j, hA i j]
        simp [BipartiteSubgraphGNN.layerStates_succ, ih.1 i, hsum]
      · have hsum : (∑ i ∈ asymmetricXStarMILP.consNeighbors j,
            net.g l ((net.layerStates asymmetricXStarMILP 0 l).1 i)
              (asymmetricXStarMILP.A i j)) =
            ∑ i ∈ asymmetricXStarMILP.consNeighbors (σ j),
              net.g l ((net.layerStates asymmetricXStarMILP 1 l).1 i)
                (asymmetricXStarMILP.A i (σ j)) := by
          rw [hcn j, hcn (σ j)]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [ih.1 i, hA i j]
        simp [BipartiteSubgraphGNN.layerStates_succ, ih.2 j, hsum]
  obtain ⟨hV, hW⟩ := hstates L
  have hsumV : ∑ i : Fin 1, (net.layerStates asymmetricXStarMILP 0 L).1 i =
      ∑ i : Fin 1, (net.layerStates asymmetricXStarMILP 1 L).1 i :=
    Finset.sum_congr rfl fun i _ ↦ hV i
  have hsumW : ∑ j : Fin 2, (net.layerStates asymmetricXStarMILP 0 L).2 j =
      ∑ j : Fin 2, (net.layerStates asymmetricXStarMILP 1 L).2 j :=
    (Finset.sum_congr rfl fun j _ ↦ hW j).trans
      (Equiv.sum_comp σ fun j ↦ (net.layerStates asymmetricXStarMILP 1 L).2 j)
  rw [BipartiteSubgraphGNN.eval_def, BipartiteSubgraphGNN.eval_def]; dsimp only; rw [hsumV, hsumW]

/-- Disproof of `thm:main` when an arbitrary LP optimal solution `xStar` is used:
`asymmetricXStar` is LP-optimal with two fractional coordinates and finite strong branching scores
`0` and `1/4`, yet every `BipartiteSubgraphGNN` gives identical outputs at both variables. -/
theorem not_thm_main_asymmetric_xStar :
    asymmetricXStarMILP.IsLPOptimal asymmetricXStar ∧
      (∀ k : ℤ, asymmetricXStar 0 ≠ k) ∧
      (∀ k : ℤ, asymmetricXStar 1 ≠ k) ∧
      asymmetricXStarMILP.HasFiniteStrongBranchingGains asymmetricXStar 0 ∧
      asymmetricXStarMILP.HasFiniteStrongBranchingGains asymmetricXStar 1 ∧
      ∀ (L : ℕ) (dV dW mV mW : ℕ → ℕ) (net : BipartiteSubgraphGNN L dV dW mV mW 1),
        ¬ (∀ j : Fin 2,
          |net.eval asymmetricXStarMILP j 0 -
            asymmetricXStarMILP.sbScore (sbWeightedMinMaxScore (1 / 2)) asymmetricXStar j| <
            1 / 8) := by
  have hnonint0 : ∀ k : ℤ, asymmetricXStar 0 ≠ k := fun k hk ↦ by
    simp only [asymmetricXStar_def, Matrix.cons_val_zero] at hk
    have hz : (1 : ℤ) = 4 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 4 * (k : ℝ))
    omega
  have hnonint1 : ∀ k : ℤ, asymmetricXStar 1 ≠ k := fun k hk ↦ by
    simp only [asymmetricXStar_def, Matrix.cons_val_one, Matrix.cons_val_zero] at hk
    have hz : (5 : ℤ) = 4 * k := by exact_mod_cast (by linarith : (5 : ℝ) = 4 * (k : ℝ))
    omega
  have hfin0 : asymmetricXStarMILP.HasFiniteStrongBranchingGains asymmetricXStar 0 := by
    rw [StandardMILP.hasFiniteStrongBranchingGains_def, asymmetricXStarMILP_lpOptVal,
      asymmetricXStarMILP_up0_lpOptVal, asymmetricXStarMILP_down0_lpOptVal]; simp
  have hfin1 : asymmetricXStarMILP.HasFiniteStrongBranchingGains asymmetricXStar 1 := by
    rw [StandardMILP.hasFiniteStrongBranchingGains_def, asymmetricXStarMILP_lpOptVal,
      asymmetricXStarMILP_up1_lpOptVal, asymmetricXStarMILP_down1_lpOptVal]; simp
  refine ⟨asymmetricXStarMILP_isLPOptimal, hnonint0, hnonint1, hfin0, hfin1,
    fun L dV dW mV mW net happrox ↦ ?_⟩
  have h0 := happrox 0; have h1 := happrox 1
  rw [asymmetricXStarMILP_sbScore_zero] at h0
  rw [asymmetricXStarMILP_sbScore_one,
    ← congrFun (bipartiteSubgraphGNN_eval_asymmetricXStarMILP net) 0] at h1
  rw [abs_lt] at h0 h1; linarith

/-! ### Main Theorem (`thm:main`) and Non-Vacuity Witness -/

/-- **Main Theorem** (`\label{thm:main}`, `main.tex:321-327`, using canonical `minNormOptSol`):
on any finite MILP dataset `D` and candidate subsets `cand x` with finite strong branching gains,
for every `δ > 0` there exists a 1D-hidden-dimension ReLU `BipartiteSubgraphGNN` uniformly
approximating `sbScore f (minNormOptSol P) j` within `δ` for all `x ∈ D` and `j ∈ cand x`. -/
theorem thm_main
    (D : Finset (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2))
    (cand : (x : Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2) → Finset (Fin x.1.2))
    (f : ℝ → ℝ → ℝ)
    (hfin : ∀ x ∈ D, ∀ j ∈ cand x,
      x.2.HasFiniteStrongBranchingGains (minNormOptSol x.2) j)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : ℕ) (net : BipartiteSubgraphGNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1),
      net.IsMLP ∧
        ∀ x ∈ D, ∀ j ∈ cand x,
          |net.eval x.2 j 0 - x.2.sbScore f (minNormOptSol x.2) j| < δ := by
  classical
  let L : ℕ := D.sup fun x ↦ 2 * (x.1.1 + x.1.2)
  let target : {m n : ℕ} → StandardMILP m n → Fin n → (Fin 1 → ℝ) := fun P j ↦
    if P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥ then ![P.sbScore f (minNormOptSol P) j] else 0
  have htarg : ∀ x₁ ∈ D, ∀ x₂ ∈ D, ∀ j₁ : Fin x₁.1.2, ∀ j₂ : Fin x₂.1.2,
      anchoredConsMultiset x₁.2 j₁ L = anchoredConsMultiset x₂.2 j₂ L →
      anchoredVarMultiset x₁.2 j₁ L = anchoredVarMultiset x₂.2 j₂ L →
      target x₁.2 j₁ = target x₂.2 j₂ := by
    intro x₁ hx₁ x₂ hx₂ j₁ j₂ hc hv
    have hL1 : 2 * (x₁.1.1 + x₁.1.2) ≤ L :=
      Finset.le_sup (f := fun x : Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2 ↦ 2 * (x.1.1 + x.1.2)) hx₁
    have hL2 : 2 * (x₂.1.1 + x₂.1.2) ≤ L :=
      Finset.le_sup (f := fun x : Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2 ↦ 2 * (x.1.1 + x.1.2)) hx₂
    have hL : x₁.1.1 + x₁.1.2 + x₂.1.1 + x₂.1.2 ≤ L := by omega
    have hc₀ : bipartiteConsMultiset x₁.2 L = bipartiteConsMultiset x₂.2 L := by
      rw [← anchoredConsMultiset_forget x₁.2 j₁ L, ← anchoredConsMultiset_forget x₂.2 j₂ L, hc]
    have hv₀ : bipartiteVarMultiset x₁.2 L = bipartiteVarMultiset x₂.2 L := by
      rw [← anchoredVarMultiset_forget x₁.2 j₁ L, ← anchoredVarMultiset_forget x₂.2 j₂ L, hv]
    have hopt := lpOptVal_eq_of_bipartiteWL_eq hL hc₀ hv₀
    by_cases hfin₁ : x₁.2.lpOptVal ≠ ⊤ ∧ x₁.2.lpOptVal ≠ ⊥
    · have hfin₂ : x₂.2.lpOptVal ≠ ⊤ ∧ x₂.2.lpOptVal ≠ ⊥ := by rwa [← hopt]
      have hsb := (sbScore_eq_of_anchoredWL_eq hL hc hv hfin₁ f).2.2.2.2.2
      simp [target, hfin₁, hfin₂, hsb]
    · have hfin₂ : ¬ (x₂.2.lpOptVal ≠ ⊤ ∧ x₂.2.lpOptVal ≠ ⊥) := by rwa [← hopt]
      simp [target, hfin₁, hfin₂]
  obtain ⟨net, hmlp, heval⟩ := exists_relu_subgraphGNN_realizing_anchoredWL D L 1 target htarg
  refine ⟨L, net, hmlp, fun x hx j hj ↦ ?_⟩
  have hfin_x : x.2.lpOptVal ≠ ⊤ ∧ x.2.lpOptVal ≠ ⊥ :=
    ((StandardMILP.hasFiniteStrongBranchingGains_def _ _ _).mp (hfin x hx j hj)).1
  have hev : net.eval x.2 j 0 = x.2.sbScore f (minNormOptSol x.2) j := by
    rw [heval x hx j]; simp [target, hfin_x]
  rw [hev, sub_self, abs_zero]; exact hδ

/-- Concrete 2-variable, 2-constraint MILP instance witnessing non-vacuity of `thm_main` with
unique LP optimum `(1/2, 1/2)` and strictly positive strong branching gains `(1/4, 1/2)`. -/
noncomputable def nonvacuityMILP : StandardMILP 2 2 where
  c := ![1, 1]; A := ![![-2, -1], ![-1, -2]]; b := ![-3 / 2, -3 / 2]
  l := fun _ ↦ ((0 : ℝ) : WithBot ℝ); u := fun _ ↦ ((2 : ℝ) : WithTop ℝ)
  r := 2; hr := le_rfl

lemma nonvacuityMILP_def :
    nonvacuityMILP =
      { c := ![1, 1], A := ![![-2, -1], ![-1, -2]], b := ![-3 / 2, -3 / 2],
        l := fun _ ↦ ((0 : ℝ) : WithBot ℝ), u := fun _ ↦ ((2 : ℝ) : WithTop ℝ),
        r := 2, hr := le_rfl } := by unfold nonvacuityMILP; rfl

private lemma nonvacuityMILP_isLPFeasible_iff (x : Fin 2 → ℝ) :
    nonvacuityMILP.IsLPFeasible x ↔
      3 / 2 ≤ 2 * x 0 + x 1 ∧ 3 / 2 ≤ x 0 + 2 * x 1 ∧
        0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 := by
  rw [StandardMILP.isLPFeasible_iff, nonvacuityMILP_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.le_def, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, WithBot.coe_le_coe, WithTop.coe_le_coe]
  exact ⟨fun ⟨⟨hA0, hA1⟩, h0, h1⟩ ↦ ⟨by linarith, by linarith, h0.1, h0.2, h1.1, h1.2⟩,
    fun ⟨hc0, hc1, h0l, h0u, h1l, h1u⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩⟩

private lemma nonvacuityMILP_dot (x : Fin 2 → ℝ) : nonvacuityMILP.c ⬝ᵥ x = x 0 + x 1 := by
  simp [nonvacuityMILP_def, dotProduct, Fin.sum_univ_two]

private lemma nonvacuityMILP_lpOptVal : nonvacuityMILP.lpOptVal = ((1 : ℝ) : EReal) := by
  have hopt : nonvacuityMILP.IsLPOptimal ![1 / 2, 1 / 2] := by
    rw [StandardMILP.isLPOptimal_def]
    refine ⟨(nonvacuityMILP_isLPFeasible_iff _).mpr (by norm_num), fun x' hx' ↦ ?_⟩
    obtain ⟨hc0, hc1, _⟩ := (nonvacuityMILP_isLPFeasible_iff x').mp hx'
    rw [nonvacuityMILP_dot, nonvacuityMILP_dot]; norm_num; linarith
  have hv := StandardMILP.lpOptVal_eq_coe_of_isLPOptimal hopt
  rwa [nonvacuityMILP_dot, show (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 +
    (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 = 1 by norm_num] at hv

private lemma nonvacuityMILP_minNormOptSol : minNormOptSol nonvacuityMILP = ![1 / 2, 1 / 2] := by
  have hopt := minNormOptSol_isLPOptimal (P := nonvacuityMILP)
    (by rw [nonvacuityMILP_lpOptVal]; exact ⟨EReal.coe_ne_top 1, EReal.coe_ne_bot 1⟩)
  rw [StandardMILP.isLPOptimal_def] at hopt
  obtain ⟨hc0, hc1, _⟩ := (nonvacuityMILP_isLPFeasible_iff _).mp hopt.1
  have hle := hopt.2 ![1 / 2, 1 / 2] ((nonvacuityMILP_isLPFeasible_iff _).mpr (by norm_num))
  rw [nonvacuityMILP_dot, nonvacuityMILP_dot] at hle; norm_num at hle
  ext j; fin_cases j <;> simp <;> linarith

private lemma nonvacuityMILP_minNormOptSol_entry (j : Fin 2) :
    minNormOptSol nonvacuityMILP j = 1 / 2 := by
  rw [nonvacuityMILP_minNormOptSol]; fin_cases j <;> rfl

private lemma nonvacuityMILP_up_lpOptVal (j : Fin 2) :
    (nonvacuityMILP.upBranchLP j (minNormOptSol nonvacuityMILP j)).lpOptVal =
      ((5 / 4 : ℝ) : EReal) := by
  have hceil : ⌈(1 / 2 : ℝ)⌉ = 1 := Int.ceil_eq_iff.mpr (by norm_num)
  rw [nonvacuityMILP_minNormOptSol_entry j]
  fin_cases j
  · refine lpOptVal_upBranch_eq (x := ![1, 1 / 4])
      ((nonvacuityMILP_isLPFeasible_iff _).mpr (by norm_num))
      (by rw [hceil]; norm_num) (fun x' hx' hb ↦ ?_) (by rw [nonvacuityMILP_dot]; norm_num)
    obtain ⟨_, hc1, _⟩ := (nonvacuityMILP_isLPFeasible_iff x').mp hx'
    rw [hceil] at hb; rw [nonvacuityMILP_dot, nonvacuityMILP_dot]; norm_num at hb ⊢; linarith
  · refine lpOptVal_upBranch_eq (x := ![1 / 4, 1])
      ((nonvacuityMILP_isLPFeasible_iff _).mpr (by norm_num))
      (by rw [hceil]; norm_num) (fun x' hx' hb ↦ ?_) (by rw [nonvacuityMILP_dot]; norm_num)
    obtain ⟨hc0, _, _⟩ := (nonvacuityMILP_isLPFeasible_iff x').mp hx'
    rw [hceil] at hb; rw [nonvacuityMILP_dot, nonvacuityMILP_dot]; norm_num at hb ⊢; linarith

private lemma nonvacuityMILP_down_lpOptVal (j : Fin 2) :
    (nonvacuityMILP.downBranchLP j (minNormOptSol nonvacuityMILP j)).lpOptVal =
      ((3 / 2 : ℝ) : EReal) := by
  have hfloor : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
  rw [nonvacuityMILP_minNormOptSol_entry j]
  fin_cases j
  · refine lpOptVal_downBranch_eq (x := ![0, 3 / 2])
      ((nonvacuityMILP_isLPFeasible_iff _).mpr (by norm_num))
      (by rw [hfloor]; norm_num) (fun x' hx' hb ↦ ?_) (by rw [nonvacuityMILP_dot]; norm_num)
    obtain ⟨hc0, _, _⟩ := (nonvacuityMILP_isLPFeasible_iff x').mp hx'
    rw [hfloor] at hb; rw [nonvacuityMILP_dot, nonvacuityMILP_dot]; norm_num at hb ⊢; linarith
  · refine lpOptVal_downBranch_eq (x := ![3 / 2, 0])
      ((nonvacuityMILP_isLPFeasible_iff _).mpr (by norm_num))
      (by rw [hfloor]; norm_num) (fun x' hx' hb ↦ ?_) (by rw [nonvacuityMILP_dot]; norm_num)
    obtain ⟨_, hc1, _⟩ := (nonvacuityMILP_isLPFeasible_iff x').mp hx'
    rw [hfloor] at hb; rw [nonvacuityMILP_dot, nonvacuityMILP_dot]; norm_num at hb ⊢; linarith

/-- Non-vacuity witness for `thm_main`: `nonvacuityMILP` has nonzero fractional canonical LP
solution `minNormOptSol nonvacuityMILP = ![1 / 2, 1 / 2]`, finite strictly positive strong
branching gains `(1 / 4, 1 / 2)` at both coordinates, and admits a ReLU `BipartiteSubgraphGNN`
approximating its strong branching scores within `1 / 8`. -/
theorem thm_main_nonvacuity_witness :
    minNormOptSol nonvacuityMILP = ![1 / 2, 1 / 2] ∧
      minNormOptSol nonvacuityMILP ≠ 0 ∧
      (∀ j : Fin 2, ∀ k : ℤ, minNormOptSol nonvacuityMILP j ≠ k) ∧
      (∀ j : Fin 2, nonvacuityMILP.HasFiniteStrongBranchingGains
        (minNormOptSol nonvacuityMILP) j) ∧
      (∀ j : Fin 2, 0 < nonvacuityMILP.sbGainPlus (minNormOptSol nonvacuityMILP) j) ∧
      (∀ j : Fin 2, 0 < nonvacuityMILP.sbGainMinus (minNormOptSol nonvacuityMILP) j) ∧
      ∃ (L : ℕ) (net : BipartiteSubgraphGNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1),
        net.IsMLP ∧
          ∀ j : Fin 2,
            |net.eval nonvacuityMILP j 0 -
              nonvacuityMILP.sbScore (sbWeightedMinMaxScore (1 / 2))
                (minNormOptSol nonvacuityMILP) j| < 1 / 8 := by
  have hne : minNormOptSol nonvacuityMILP ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 0; rw [nonvacuityMILP_minNormOptSol] at h; norm_num at h
  have hfrac : ∀ j : Fin 2, ∀ k : ℤ, minNormOptSol nonvacuityMILP j ≠ k := by
    rw [nonvacuityMILP_minNormOptSol]; intro j k hk
    have hj : (1 / 2 : ℝ) = (k : ℝ) := by fin_cases j <;> simpa using hk
    have hz : (1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ))
    omega
  have hfin : ∀ j : Fin 2,
      nonvacuityMILP.HasFiniteStrongBranchingGains (minNormOptSol nonvacuityMILP) j := fun j ↦ by
    rw [StandardMILP.hasFiniteStrongBranchingGains_def, nonvacuityMILP_lpOptVal,
      nonvacuityMILP_up_lpOptVal j, nonvacuityMILP_down_lpOptVal j]
    exact ⟨⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩,
      ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩⟩
  have hgplus : ∀ j : Fin 2,
      0 < nonvacuityMILP.sbGainPlus (minNormOptSol nonvacuityMILP) j := fun j ↦ by
    simp only [StandardMILP.sbGainPlus_def, nonvacuityMILP_lpOptVal,
      nonvacuityMILP_up_lpOptVal j, EReal.toReal_coe]; norm_num
  have hgminus : ∀ j : Fin 2,
      0 < nonvacuityMILP.sbGainMinus (minNormOptSol nonvacuityMILP) j := fun j ↦ by
    simp only [StandardMILP.sbGainMinus_def, nonvacuityMILP_lpOptVal,
      nonvacuityMILP_down_lpOptVal j, EReal.toReal_coe]; norm_num
  let D : Finset (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2) := {⟨(2, 2), nonvacuityMILP⟩}
  let cand : (x : Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2) → Finset (Fin x.1.2) := fun _ ↦ Finset.univ
  have hfinD : ∀ x ∈ D, ∀ j ∈ cand x,
      x.2.HasFiniteStrongBranchingGains (minNormOptSol x.2) j := by
    intro x hx j _; simp only [D, Finset.mem_singleton] at hx; subst hx; exact hfin j
  obtain ⟨L, net, hmlp, happrox⟩ :=
    thm_main D cand (sbWeightedMinMaxScore (1 / 2)) hfinD (by norm_num : (0 : ℝ) < 1 / 8)
  exact ⟨nonvacuityMILP_minNormOptSol, hne, hfrac, hfin, hgplus, hgminus, L, net, hmlp,
    fun j ↦ happrox ⟨(2, 2), nonvacuityMILP⟩ (Finset.mem_singleton.mpr rfl) j (Finset.mem_univ j)⟩

end Papers.arxiv_2512_09355
