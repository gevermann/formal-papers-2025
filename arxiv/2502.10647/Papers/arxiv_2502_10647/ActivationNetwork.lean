module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan T. Barron, "A Power Transform",
   arXiv:2502.10647 (v1), https://arxiv.org/abs/2502.10647. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Backpropagation
public import Papers.arxiv_2502_10647.SignedTransform

/-!
# Neural Network (MLP) Equivalence Theorem (`arXiv:2502.10647v1`)

Formalizes the Section 6 MLP equivalence theorem (L317) of Jonathan T. Barron's *A Power
Transform* under standard Lean axioms: any multi-layer perceptron (`ANNChain` or bundled `ANN`)
with smooth activations `{softplus, sigmoid, tanh, id}` (or `{softplus, sigmoid, tanh, elu 1, id}`)
is realized by an equivalent deeper network using only `powerTransform` (respectively
`signedPowerTransform`) activations.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_10647

open Real NeuralNetwork

/-! ### 6. Neural Network (MLP) Equivalence Theorem (L317) -/

private def scalarAffineLayer (d : ℕ) (α β : ℝ) : AffineLayer d d :=
  ⟨Matrix.diagonal (fun _ ↦ α), fun _ ↦ β⟩

private lemma scalarAffineLayer_eval_def {d : ℕ} (α β : ℝ) (v : Fin d → ℝ) :
    (scalarAffineLayer d α β).eval v = fun i ↦ α * v i + β := by
  ext i; rw [AffineLayer.eval_apply, scalarAffineLayer, Matrix.mulVec_diagonal]

private def scaleBiasLayer {m k : ℕ} (L : AffineLayer m k) (α β : ℝ) : AffineLayer m k :=
  ⟨α • L.weight, fun i ↦ α * L.bias i + β⟩

private lemma scaleBiasLayer_eval_def {m k : ℕ} (L : AffineLayer m k) (α β : ℝ) (v : Fin m → ℝ) :
    (scaleBiasLayer L α β).eval v = fun i ↦ α * L.eval v i + β := by
  ext i; rw [AffineLayer.eval_apply, scaleBiasLayer, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    AffineLayer.eval_apply]; ring

private def concatChain {m k n : ℕ} : ANNChain m k → ANNChain k n → ANNChain m n
  | ANNChain.single L, c₂ => ANNChain.cons L c₂
  | ANNChain.cons head tail, c₂ => ANNChain.cons head (concatChain tail c₂)

private lemma concatChain_realizeLayerwise {m k n : ℕ} (c₁ : ANNChain m k) (c₂ : ANNChain k n)
    (σ₁ σ₂ σ : ℕ → ℝ → ℝ)
    (h₁ : ∀ j < c₁.length, σ j = σ₁ j) (h₂ : ∀ j, σ (c₁.length + j) = σ₂ j)
    (x : Fin m → ℝ) :
    (concatChain c₁ c₂).realizeLayerwise σ x =
      c₂.realizeLayerwise σ₂ (c₁.realizeLayerwise σ₁ x) := by
  induction c₁ generalizing σ σ₁ with
  | single L =>
    have ht : (fun j ↦ σ (j + 1)) = σ₂ := funext fun j ↦ by
      simpa [ANNChain.length_single, Nat.add_comm] using h₂ j
    rw [concatChain, ANNChain.realizeLayerwise_cons, ANNChain.realizeLayerwise_single,
      h₁ 0 (by simp), ht]
  | cons head tail ih =>
    rw [concatChain, ANNChain.realizeLayerwise_cons, ANNChain.realizeLayerwise_cons,
      h₁ 0 (by simp only [ANNChain.length_cons]; omega)]
    exact ih c₂ (fun j ↦ σ₁ (j + 1)) (fun j ↦ σ (j + 1))
      (fun j hj ↦ h₁ (j + 1) (by simp only [ANNChain.length_cons]; omega))
      (fun j ↦ by simpa [ANNChain.length_cons, Nat.add_right_comm] using h₂ j) _

private lemma exists_annChain_of_single {ι : Type*} (F : ι → ℝ → ℝ) (P : (ℝ → ℝ) → Prop)
    (hstep : ∀ {p q : ℕ} (L : AffineLayer p q) (a : ℝ → ℝ), P a →
      ∃ (c' : ANNChain p q) (θ' : ℕ → ι), ∀ x : Fin p → ℝ,
        c'.realizeLayerwise (fun j z ↦ F (θ' j) z) x = multidimAct a (L.eval x))
    {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (hσ : ∀ k < c.length, P (σ k)) :
    ∃ (c' : ANNChain m n) (θ : ℕ → ι), ∀ x : Fin m → ℝ,
      c'.realizeLayerwise (fun j z ↦ F (θ j) z) x = c.realizeLayerwise σ x := by
  induction c generalizing σ with
  | single L => exact hstep L (σ 0) (hσ 0 (by simp))
  | cons head tail ih =>
    obtain ⟨c₁, θ₁, h₁⟩ := hstep head (σ 0) (hσ 0 (by simp only [ANNChain.length_cons]; omega))
    obtain ⟨c₂, θ₂, h₂⟩ := ih (fun j ↦ σ (j + 1)) fun j hj ↦
      hσ (j + 1) (by simp only [ANNChain.length_cons]; omega)
    refine ⟨concatChain c₁ c₂, fun j ↦ if j < c₁.length then θ₁ j else θ₂ (j - c₁.length),
      fun x ↦ ?_⟩
    rw [concatChain_realizeLayerwise c₁ c₂ (fun j z ↦ F (θ₁ j) z) (fun j z ↦ F (θ₂ j) z)
        (fun j z ↦ F (if j < c₁.length then θ₁ j else θ₂ (j - c₁.length)) z)
        (fun j hj ↦ by simp [hj]) (fun j ↦ by simp) x,
      h₁ x, h₂, ANNChain.realizeLayerwise_cons]

private lemma single_powerLayer {m n : ℕ} (L : AffineLayer m n) {a : ℝ → ℝ}
    (ha : a = Real.softplus ∨ a = Real.sigmoid ∨ a = Real.tanh ∨ a = id) :
    ∃ (c' : ANNChain m n) (lam' : ℕ → EReal), ∀ x : Fin m → ℝ,
      c'.realizeLayerwise (fun j z ↦ powerTransform z (lam' j)) x = multidimAct a (L.eval x) := by
  rcases ha with rfl | rfl | rfl | rfl
  · refine ⟨ANNChain.cons L (ANNChain.single (scalarAffineLayer n 1 1)),
      fun j ↦ match j with | 0 => (1 : EReal) | _ => (-1 : EReal), fun x ↦ ?_⟩
    rw [ANNChain.realizeLayerwise_cons, ANNChain.realizeLayerwise_single,
      scalarAffineLayer_eval_def]
    ext i; simp only [multidimAct_apply, one_mul, add_comm _ (1 : ℝ)]
    exact (softplus_eq_powerTransform _).symm
  · refine ⟨ANNChain.cons (scaleBiasLayer L 1 (Real.log 2))
      (ANNChain.cons (scalarAffineLayer n 1 1) (ANNChain.single (scalarAffineLayer n (1 / 2) 0))),
      fun j ↦ match j with | 0 => (1 : EReal) | 1 => (-2 : EReal) | _ => (0 : EReal), fun x ↦ ?_⟩
    rw [ANNChain.realizeLayerwise_cons, ANNChain.realizeLayerwise_cons,
      ANNChain.realizeLayerwise_single, scaleBiasLayer_eval_def, scalarAffineLayer_eval_def,
      scalarAffineLayer_eval_def]
    ext i; simp only [multidimAct_apply, one_mul, add_zero, powerTransform_zero_param,
      add_comm _ (1 : ℝ)]
    exact (sigmoid_eq_powerTransform _).symm
  · refine ⟨ANNChain.cons (scaleBiasLayer L 2 0)
      (ANNChain.cons (scalarAffineLayer n 1 0) (ANNChain.single (scalarAffineLayer n (1 / 2) 0))),
      fun j ↦ match j with | 0 => (1 : EReal) | 1 => (-2 : EReal) | _ => (0 : EReal), fun x ↦ ?_⟩
    rw [ANNChain.realizeLayerwise_cons, ANNChain.realizeLayerwise_cons,
      ANNChain.realizeLayerwise_single, scaleBiasLayer_eval_def, scalarAffineLayer_eval_def,
      scalarAffineLayer_eval_def]
    ext i; simp only [multidimAct_apply, one_mul, add_zero, powerTransform_zero_param]
    exact (tanh_eq_powerTransform _).symm
  · refine ⟨ANNChain.single L, fun _ ↦ (0 : EReal), fun x ↦ ?_⟩
    ext i; simp [ANNChain.realizeLayerwise_single, multidimAct_apply]

private lemma single_signedPowerLayer {m n : ℕ} (L : AffineLayer m n) {a : ℝ → ℝ}
    (ha : a = Real.softplus ∨ a = Real.sigmoid ∨ a = Real.tanh ∨ a = Real.elu 1 ∨ a = id) :
    ∃ (c' : ANNChain m n) (θ : ℕ → EReal × EReal), ∀ x : Fin m → ℝ,
      c'.realizeLayerwise (fun j z ↦ signedPowerTransform z (θ j).1 (θ j).2) x =
        multidimAct a (L.eval x) := by
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · refine ⟨ANNChain.cons L (ANNChain.single (scalarAffineLayer n 1 1)),
      fun j ↦ match j with | 0 => (1, ⊥) | _ => (-1, 0), fun x ↦ ?_⟩
    rw [ANNChain.realizeLayerwise_cons, ANNChain.realizeLayerwise_single,
      scalarAffineLayer_eval_def]
    ext i; simp only [multidimAct_apply, one_mul]; exact (softplus_eq_signedPowerTransform _ _).symm
  · refine ⟨ANNChain.cons (scaleBiasLayer L 1 (Real.log 2))
      (ANNChain.cons (scalarAffineLayer n 1 1) (ANNChain.single (scalarAffineLayer n (1 / 2) 0))),
      fun j ↦ match j with | 0 => (1, ⊥) | 1 => (-2, 0) | _ => (0, 0), fun x ↦ ?_⟩
    rw [ANNChain.realizeLayerwise_cons, ANNChain.realizeLayerwise_cons,
      ANNChain.realizeLayerwise_single, scaleBiasLayer_eval_def, scalarAffineLayer_eval_def,
      scalarAffineLayer_eval_def]
    ext i; simp only [multidimAct_apply, one_mul, add_zero, signedPowerTransform_id]
    exact (sigmoid_eq_signedPowerTransform _ _).symm
  · refine ⟨ANNChain.cons (scaleBiasLayer L 2 0)
      (ANNChain.cons (scalarAffineLayer n 1 0) (ANNChain.single (scalarAffineLayer n (1 / 2) 0))),
      fun j ↦ match j with | 0 => (1, ⊥) | 1 => (-2, 2) | _ => (0, 0), fun x ↦ ?_⟩
    rw [ANNChain.realizeLayerwise_cons, ANNChain.realizeLayerwise_cons,
      ANNChain.realizeLayerwise_single, scaleBiasLayer_eval_def, scalarAffineLayer_eval_def,
      scalarAffineLayer_eval_def]
    ext i; simp only [multidimAct_apply, one_mul, add_zero, signedPowerTransform_id]
    exact (tanh_eq_signedPowerTransform _).symm
  · refine ⟨ANNChain.single L, fun _ ↦ (0, ⊥), fun x ↦ ?_⟩
    ext i; simp [ANNChain.realizeLayerwise_single, multidimAct_apply, signedPowerTransform_elu]
  · refine ⟨ANNChain.single L, fun _ ↦ (0, 0), fun x ↦ ?_⟩
    ext i; simp [ANNChain.realizeLayerwise_single, multidimAct_apply, signedPowerTransform_id]

/-- Scalar `ANNChain 1 1` realization of `Real.softplus` via `powerTransform`. -/
theorem softplus_eq_annChain_powerTransform :
    ∃ (c : ANNChain 1 1) (lam : ℕ → EReal), ∀ x : ℝ,
      c.realizeLayerwise (fun j z ↦ powerTransform z (lam j)) (fun _ ↦ x) 0 = Real.softplus x := by
  obtain ⟨c, lam, hc⟩ := single_powerLayer (scalarAffineLayer 1 1 0) (Or.inl rfl)
  exact ⟨c, lam, fun x ↦ by simpa [scalarAffineLayer_eval_def] using congrFun (hc (fun _ ↦ x)) 0⟩

/-- Scalar `ANNChain 1 1` realization of `Real.sigmoid` via `powerTransform`. -/
theorem sigmoid_eq_annChain_powerTransform :
    ∃ (c : ANNChain 1 1) (lam : ℕ → EReal), ∀ x : ℝ,
      c.realizeLayerwise (fun j z ↦ powerTransform z (lam j)) (fun _ ↦ x) 0 = Real.sigmoid x := by
  obtain ⟨c, lam, hc⟩ := single_powerLayer (scalarAffineLayer 1 1 0) (Or.inr (Or.inl rfl))
  exact ⟨c, lam, fun x ↦ by simpa [scalarAffineLayer_eval_def] using congrFun (hc (fun _ ↦ x)) 0⟩

/-- Scalar `ANNChain 1 1` realization of `Real.tanh` via `powerTransform`. -/
theorem tanh_eq_annChain_powerTransform :
    ∃ (c : ANNChain 1 1) (lam : ℕ → EReal), ∀ x : ℝ,
      c.realizeLayerwise (fun j z ↦ powerTransform z (lam j)) (fun _ ↦ x) 0 = Real.tanh x := by
  obtain ⟨c, lam, hc⟩ := single_powerLayer (scalarAffineLayer 1 1 0) (Or.inr (Or.inr (Or.inl rfl)))
  exact ⟨c, lam, fun x ↦ by simpa [scalarAffineLayer_eval_def] using congrFun (hc (fun _ ↦ x)) 0⟩

/-- MLP equivalence theorem (`ANNChain`, layerwise): every `ANNChain` with layer activations in
`{softplus, sigmoid, tanh, id}` is equivalent to one using only `powerTransform` (L317). -/
theorem exists_annChain_powerTransform_eq_realizeLayerwise {m n : ℕ} (c : ANNChain m n)
    (σ : ℕ → ℝ → ℝ)
    (hσ : ∀ k < c.length,
      σ k = Real.softplus ∨ σ k = Real.sigmoid ∨ σ k = Real.tanh ∨ σ k = id) :
    ∃ (c' : ANNChain m n) (lam : ℕ → EReal), ∀ x : Fin m → ℝ,
      c'.realizeLayerwise (fun j z ↦ powerTransform z (lam j)) x = c.realizeLayerwise σ x :=
  exists_annChain_of_single (fun lam z ↦ powerTransform z lam)
    (fun a ↦ a = Real.softplus ∨ a = Real.sigmoid ∨ a = Real.tanh ∨ a = id)
    (fun L _ ha ↦ single_powerLayer L ha) c σ hσ

/-- MLP equivalence theorem (`ANNChain`, uniform hidden activation): every `ANNChain` with hidden
activation in `{softplus, sigmoid, tanh, id}` is realized via `powerTransform` (L317). -/
theorem exists_annChain_powerTransform_eq_realize {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ)
    (ha : a = Real.softplus ∨ a = Real.sigmoid ∨ a = Real.tanh ∨ a = id) :
    ∃ (c' : ANNChain m n) (lam : ℕ → EReal), ∀ x : Fin m → ℝ,
      c'.realizeLayerwise (fun j z ↦ powerTransform z (lam j)) x = c.realize a x := by
  obtain ⟨c', lam, hc'⟩ := exists_annChain_powerTransform_eq_realizeLayerwise c (c.hiddenAct a)
    fun _ _ ↦ by rw [ANNChain.hiddenAct_def]; split_ifs; exacts [ha, Or.inr (Or.inr (Or.inr rfl))]
  exact ⟨c', lam, fun x ↦ by rw [hc' x, ANNChain.realizeLayerwise_hiddenAct]⟩

/-- Bundled `ANN` layerwise equivalence using only `powerTransform` activations (L317). -/
theorem exists_ann_powerTransform_eq_realizeLayerwise (Φ : ANN) (σ : ℕ → ℝ → ℝ)
    (hσ : ∀ k < Φ.length,
      σ k = Real.softplus ∨ σ k = Real.sigmoid ∨ σ k = Real.tanh ∨ σ k = id) :
    ∃ (Φ' : ANN) (hin : Φ'.inDim = Φ.inDim) (hout : Φ'.outDim = Φ.outDim) (lam : ℕ → EReal),
      ∀ x : Fin Φ.inDim → ℝ,
        castVec hout.symm (Φ'.realizeLayerwise (fun j z ↦ powerTransform z (lam j))
          (castVec hin x)) = Φ.realizeLayerwise σ x := by
  obtain ⟨c', lam, hc'⟩ := exists_annChain_powerTransform_eq_realizeLayerwise Φ.chain σ hσ
  exact ⟨⟨Φ.inDim, Φ.outDim, c'⟩, rfl, rfl, lam, fun x ↦ hc' x⟩

/-- Bundled `ANN` uniform-activation equivalence using only `powerTransform` activations (L317). -/
theorem exists_ann_powerTransform_eq_realize (Φ : ANN) (a : ℝ → ℝ)
    (ha : a = Real.softplus ∨ a = Real.sigmoid ∨ a = Real.tanh ∨ a = id) :
    ∃ (Φ' : ANN) (hin : Φ'.inDim = Φ.inDim) (hout : Φ'.outDim = Φ.outDim) (lam : ℕ → EReal),
      ∀ x : Fin Φ.inDim → ℝ,
        castVec hout.symm (Φ'.realizeLayerwise (fun j z ↦ powerTransform z (lam j))
          (castVec hin x)) = Φ.realize a x := by
  obtain ⟨c', lam, hc'⟩ := exists_annChain_powerTransform_eq_realize Φ.chain a ha
  exact ⟨⟨Φ.inDim, Φ.outDim, c'⟩, rfl, rfl, lam, fun x ↦ hc' x⟩

/-- MLP equivalence (`ANNChain`, layerwise) with `signedPowerTransform`, also covering `elu 1`. -/
theorem exists_annChain_signedPowerTransform_eq_realizeLayerwise {m n : ℕ} (c : ANNChain m n)
    (σ : ℕ → ℝ → ℝ)
    (hσ : ∀ k < c.length,
      σ k = Real.softplus ∨ σ k = Real.sigmoid ∨ σ k = Real.tanh ∨ σ k = Real.elu 1 ∨ σ k = id) :
    ∃ (c' : ANNChain m n) (lamPos lamNeg : ℕ → EReal), ∀ x : Fin m → ℝ,
      c'.realizeLayerwise (fun j z ↦ signedPowerTransform z (lamPos j) (lamNeg j)) x =
        c.realizeLayerwise σ x := by
  obtain ⟨c', θ, hc'⟩ :=
    exists_annChain_of_single (fun (p : EReal × EReal) z ↦ signedPowerTransform z p.1 p.2)
      (fun a ↦ a = Real.softplus ∨ a = Real.sigmoid ∨ a = Real.tanh ∨ a = Real.elu 1 ∨ a = id)
      (fun L _ ha ↦ single_signedPowerLayer L ha) c σ hσ
  exact ⟨c', fun j ↦ (θ j).1, fun j ↦ (θ j).2, hc'⟩

/-- MLP equivalence (`ANNChain`, uniform hidden activation) with `signedPowerTransform`. -/
theorem exists_annChain_signedPowerTransform_eq_realize {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ)
    (ha : a = Real.softplus ∨ a = Real.sigmoid ∨ a = Real.tanh ∨ a = Real.elu 1 ∨ a = id) :
    ∃ (c' : ANNChain m n) (lamPos lamNeg : ℕ → EReal), ∀ x : Fin m → ℝ,
      c'.realizeLayerwise (fun j z ↦ signedPowerTransform z (lamPos j) (lamNeg j)) x =
        c.realize a x := by
  obtain ⟨c', lp, ln, hc'⟩ := exists_annChain_signedPowerTransform_eq_realizeLayerwise c
    (c.hiddenAct a) fun _ _ ↦ by
      rw [ANNChain.hiddenAct_def]; split_ifs
      exacts [ha, Or.inr (Or.inr (Or.inr (Or.inr rfl)))]
  exact ⟨c', lp, ln, fun x ↦ by rw [hc' x, ANNChain.realizeLayerwise_hiddenAct]⟩

/-- Bundled `ANN` layerwise equivalence using only `signedPowerTransform` activations (L317). -/
theorem exists_ann_signedPowerTransform_eq_realizeLayerwise (Φ : ANN) (σ : ℕ → ℝ → ℝ)
    (hσ : ∀ k < Φ.length,
      σ k = Real.softplus ∨ σ k = Real.sigmoid ∨ σ k = Real.tanh ∨ σ k = Real.elu 1 ∨ σ k = id) :
    ∃ (Φ' : ANN) (hin : Φ'.inDim = Φ.inDim) (hout : Φ'.outDim = Φ.outDim)
      (lamPos lamNeg : ℕ → EReal), ∀ x : Fin Φ.inDim → ℝ,
        castVec hout.symm (Φ'.realizeLayerwise
          (fun j z ↦ signedPowerTransform z (lamPos j) (lamNeg j)) (castVec hin x)) =
          Φ.realizeLayerwise σ x := by
  obtain ⟨c', lp, ln, hc'⟩ := exists_annChain_signedPowerTransform_eq_realizeLayerwise Φ.chain σ hσ
  exact ⟨⟨Φ.inDim, Φ.outDim, c'⟩, rfl, rfl, lp, ln, fun x ↦ hc' x⟩

/-- Bundled `ANN` uniform-activation equivalence using only `signedPowerTransform` activations
(L317). -/
theorem exists_ann_signedPowerTransform_eq_realize (Φ : ANN) (a : ℝ → ℝ)
    (ha : a = Real.softplus ∨ a = Real.sigmoid ∨ a = Real.tanh ∨ a = Real.elu 1 ∨ a = id) :
    ∃ (Φ' : ANN) (hin : Φ'.inDim = Φ.inDim) (hout : Φ'.outDim = Φ.outDim)
      (lamPos lamNeg : ℕ → EReal), ∀ x : Fin Φ.inDim → ℝ,
        castVec hout.symm (Φ'.realizeLayerwise
          (fun j z ↦ signedPowerTransform z (lamPos j) (lamNeg j)) (castVec hin x)) =
          Φ.realize a x := by
  obtain ⟨c', lp, ln, hc'⟩ := exists_annChain_signedPowerTransform_eq_realize Φ.chain a ha
  exact ⟨⟨Φ.inDim, Φ.outDim, c'⟩, rfl, rfl, lp, ln, fun x ↦ hc' x⟩

end Papers.arxiv_2502_10647
