module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Alcalde, Giovanni Fantuzzi, Enrique
   Zuazua, "Exact Sequence Interpolation with Transformers", arXiv:2502.02270 (v4),
   https://arxiv.org/abs/2502.02270v4, DOI: https://doi.org/10.1007/s44439-026-00005-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Semicontinuity.Basic
public import Papers.arxiv_2502_02270.Architecture

/-!
# Regularized Training and Tikhonov Convergence for Softmax Transformers

This module formalizes, under standard Lean axioms, Section 2 of Albert Alcalde, Giovanni Fantuzzi,
and Enrique Zuazua, *Exact Sequence Interpolation with Transformers* (`arXiv:2502.02270v4`),
establishing continuous parameter dependence of softmax transformers, the Tikhonov-regularized
training objective and its constrained minimum-regularizer counterpart, existence and
zero-regularization convergence of global minimizers, and the concrete squared Hausdorff loss and
squared $\ell^2$ regularizer.

## Main declarations

* `SALayer.continuous_evalSoftmax_uncurry`,
  `TransformerBlock.continuous_evalSoftmax`,
  `Transformer.continuous_evalSoftmax`,
  `Transformer.continuous_evalSoftmax_of_affine`,
  `decodeTransformer`, `continuous_evalSoftmax_decodeTransformer`,
  `decodeLowRankTransformer`, `effectiveParamCount_eq_mul_lowRankBlockParamDim`,
  `continuous_evalSoftmax_decodeLowRankTransformer`: joint and parameter-wise
  continuity of softmax self-attention, blocks, and fixed-depth full and low-rank/scalar
  softmax transformers.
* `interpolatingParamSet`,
  `tikhonovObjective`,
  `exists_isMinOn_tikhonovObjective`,
  `exists_isMinOn_tikhonovObjective_of_coercive`: exact interpolating parameter set,
  Tikhonov-regularized training objective $F_\varepsilon$, and existence of global minimizers
  under compact sublevel sets or coercivity.
* `exists_isMinOn_interpolatingParamSet`,
  `tikhonovObjective_le_mul_min`,
  `reg_le_min_of_isMinOn_tikhonovObjective`,
  `exists_subseq_tendsto_of_isMinOn_tikhonovObjective`,
  `isMinOn_interpolatingParamSet_of_tendsto_subseq`,
  `tikhonov_regularization_convergence`,
  `tikhonov_regularization_convergence_of_coercive`: four-part Tikhonov regularization
  convergence theorem (Proposition 2.1) linking unconstrained minimizers as $\varepsilon \to 0^+$
  to constrained minimum-regularizer interpolating parameters.
* `sqHausdorffLoss`, `l2SqRegularizer`,
  `tikhonov_regularization_convergence_sqHausdorff_l2`,
  `tikhonov_regularization_convergence_lowRank_sqHausdorff_l2`: squared Hausdorff
  loss (including its single-point target simplification), squared $\ell^2$ regularizer, and
  specialization to both full and low-rank/scalar parameter decodings (Example 2.2).

## Source correspondence

* Section 2 (`\label{sec:implicationsTraining}`, `sn-article.tex` lines 430–434) & Section 3.3
  (`\label{ss:theTransformer}`, `sn-article.tex` lines 529–533):
  `SALayer.continuous_evalSoftmax_uncurry`, `TransformerBlock.continuous_evalSoftmax`,
  `Transformer.continuous_evalSoftmax`, `Transformer.continuous_evalSoftmax_of_affine`,
  `decodeTransformer`, `continuous_evalSoftmax_decodeTransformer`,
  `decodeLowRankTransformer`, `effectiveParamCount_eq_mul_lowRankBlockParamDim`,
  `continuous_evalSoftmax_decodeLowRankTransformer`.
* Section 2 (`\label{eq:tikhonov.obj}`, `sn-article.tex`
  lines 388–396):
  `interpolatingParamSet`, `tikhonovObjective`, `exists_isMinOn_tikhonovObjective`,
  `exists_isMinOn_tikhonovObjective_of_coercive`.
* Section 2 (Proposition 2.1 / `\label{prop:tikhonovProposition}`, `sn-article.tex`
  lines 399–407):
  `exists_isMinOn_interpolatingParamSet`, `tikhonovObjective_le_mul_min`,
  `reg_le_min_of_isMinOn_tikhonovObjective`,
  `exists_subseq_tendsto_of_isMinOn_tikhonovObjective`,
  `isMinOn_interpolatingParamSet_of_tendsto_subseq`, `tikhonov_regularization_convergence`,
  `tikhonov_regularization_convergence_of_coercive`.
* Section 2 (Example 2.2 / `\label{ex:tikhonov}`, `sn-article.tex` lines 445–455):
  `sqHausdorffLoss`, `sqHausdorffLoss_singleton_right`, `l2SqRegularizer`,
  `tendsto_cocompact_l2SqRegularizer`, `isCompact_sublevel_l2SqRegularizer`,
  `tikhonov_regularization_convergence_sqHausdorff_l2`,
  `tikhonov_regularization_convergence_lowRank_sqHausdorff_l2`.

## Formalization notes

None.
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix BigOperators Topology

namespace Papers.arxiv_2502_02270

/-! ### Section 2 (Remarks): Continuous Parameter Dependence of Softmax Transformers -/

private lemma ff_evalSeq_eq {d d' n : ℕ} (p : FFLayer d d') (X : TokenSeq d n) :
    p.evalSeq X = fun i ↦ p.evalToken (X i) := rfl

private lemma softmaxWeight_eq {d n : ℕ} (τ : ℝ) (X : TokenSeq d n)
    (A : Matrix (Fin d) (Fin d) ℝ) (i ℓ : Fin n) :
    softmaxWeight τ X A i ℓ =
      Real.exp (⟪matVec A (X i), X ℓ⟫ / τ) /
        ∑ k : Fin n, Real.exp (⟪matVec A (X i), X k⟫ / τ) := rfl

private lemma softmaxMean_eq {d n : ℕ} (τ : ℝ) (X : TokenSeq d n)
    (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    softmaxMean τ X A i = ∑ ℓ : Fin n, softmaxWeight τ X A i ℓ • X ℓ := rfl

private lemma sa_evalSoftmax_eq {d n : ℕ} (τ : ℝ) (p : SALayer d) (X : TokenSeq d n) :
    p.evalSoftmax τ X = fun i ↦ p.ρ • X i + matVec p.V (softmaxMean τ X p.A i) := rfl

private lemma block_evalSoftmax_eq {d d' n : ℕ} (τ : ℝ) (B : TransformerBlock d d')
    (X : TokenSeq d n) :
    B.evalSoftmax τ X = B.sa.evalSoftmax τ (B.ff.evalSeq X) := rfl

/-- Feed-forward sequence evaluation depends continuously on all parameters and the input sequence
over any topological parameter space $\Theta$. -/
theorem FFLayer.continuous_evalSeq {Θ : Type*} [TopologicalSpace Θ] {d d' n : ℕ}
    {η : Θ → ℝ} {W : Θ → Matrix (Fin d) (Fin d') ℝ} {U : Θ → Matrix (Fin d') (Fin d) ℝ}
    {b : Θ → Token d'} {X : Θ → TokenSeq d n}
    (hη : Continuous η) (hW : Continuous W) (hU : Continuous U) (hb : Continuous b)
    (hX : Continuous X) :
    Continuous fun θ ↦ (FFLayer.mk (η θ) (W θ) (U θ) (b θ)).evalSeq (X θ) := by
  simp_rw [ff_evalSeq_eq]
  exact continuous_pi fun i ↦ FFLayer.continuous_evalToken_uncurry.comp
    (hη.prodMk (hW.prodMk (hU.prodMk (hb.prodMk ((continuous_apply i).comp hX)))))

/-- Softmax attention weights depend continuously on the score matrix $A$ and the input sequence
$X$ at fixed temperature $\tau$. -/
theorem continuous_softmaxWeight {Θ : Type*} [TopologicalSpace Θ] {d n : ℕ} (τ : ℝ)
    {X : Θ → TokenSeq d n} {A : Θ → Matrix (Fin d) (Fin d) ℝ}
    (hX : Continuous X) (hA : Continuous A) (i ℓ : Fin n) :
    Continuous fun θ ↦ softmaxWeight τ (X θ) (A θ) i ℓ := by
  simp_rw [softmaxWeight_eq]
  have hscore : ∀ k : Fin n, Continuous fun θ ↦ Real.exp (⟪matVec (A θ) (X θ i), X θ k⟫ / τ) :=
    fun k ↦ Real.continuous_exp.comp
      (((continuous_matVec.comp (hA.prodMk ((continuous_apply i).comp hX))).inner
        ((continuous_apply k).comp hX)).div_const τ)
  refine (hscore ℓ).div (continuous_finsetSum Finset.univ fun k _ ↦ hscore k) fun θ ↦ ?_
  exact ne_of_gt (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩)

/-- Softmax attention means depend continuously on the score matrix $A$ and the input sequence
$X$ at fixed temperature $\tau$. -/
theorem continuous_softmaxMean {Θ : Type*} [TopologicalSpace Θ] {d n : ℕ} (τ : ℝ)
    {X : Θ → TokenSeq d n} {A : Θ → Matrix (Fin d) (Fin d) ℝ}
    (hX : Continuous X) (hA : Continuous A) (i : Fin n) :
    Continuous fun θ ↦ softmaxMean τ (X θ) (A θ) i := by
  simp_rw [softmaxMean_eq]
  exact continuous_finsetSum Finset.univ fun ℓ _ ↦
    (continuous_softmaxWeight τ hX hA i ℓ).smul ((continuous_apply ℓ).comp hX)

/-- Softmax self-attention evaluation depends continuously on the parameters $(\rho, V, A)$ and
the input sequence $X$ over any topological parameter space $\Theta$. -/
theorem SALayer.continuous_evalSoftmax {Θ : Type*} [TopologicalSpace Θ] {d n : ℕ} (τ : ℝ)
    {ρ : Θ → ℝ} {V A : Θ → Matrix (Fin d) (Fin d) ℝ} {X : Θ → TokenSeq d n}
    (hρ : Continuous ρ) (hV : Continuous V) (hA : Continuous A) (hX : Continuous X) :
    Continuous fun θ ↦ (SALayer.mk (ρ θ) (V θ) (A θ)).evalSoftmax τ (X θ) := by
  simp_rw [sa_evalSoftmax_eq]
  exact continuous_pi fun i ↦ (hρ.smul ((continuous_apply i).comp hX)).add
    (continuous_matVec.comp (hV.prodMk (continuous_softmaxMean τ hX hA i)))

/-- Softmax self-attention evaluation is jointly continuous in $(\rho, V, A, X)$. -/
theorem SALayer.continuous_evalSoftmax_uncurry {d n : ℕ} (τ : ℝ) :
    Continuous (fun q :
        ℝ × Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ × TokenSeq d n ↦
      (SALayer.mk q.1 q.2.1 q.2.2.1).evalSoftmax τ q.2.2.2) :=
  SALayer.continuous_evalSoftmax τ continuous_fst (continuous_fst.comp continuous_snd)
    (continuous_fst.comp (continuous_snd.comp continuous_snd))
    (continuous_snd.comp (continuous_snd.comp continuous_snd))

/-- Softmax evaluation of a parameterized transformer block depends continuously on $\theta$ and
$X$ whenever all seven parameter components are continuous in $\theta$. -/
theorem TransformerBlock.continuous_evalSoftmax {Θ : Type*} [TopologicalSpace Θ] {d d' n : ℕ}
    (τ : ℝ) {B : Θ → TransformerBlock d d'} {X : Θ → TokenSeq d n}
    (hη : Continuous fun θ ↦ (B θ).ff.η) (hW : Continuous fun θ ↦ (B θ).ff.W)
    (hU : Continuous fun θ ↦ (B θ).ff.U) (hb : Continuous fun θ ↦ (B θ).ff.b)
    (hρ : Continuous fun θ ↦ (B θ).sa.ρ) (hV : Continuous fun θ ↦ (B θ).sa.V)
    (hA : Continuous fun θ ↦ (B θ).sa.A) (hX : Continuous X) :
    Continuous fun θ ↦ (B θ).evalSoftmax τ (X θ) := by
  simp_rw [block_evalSoftmax_eq]
  have hff : Continuous fun θ ↦ (B θ).ff.evalSeq (X θ) := by
    simpa using FFLayer.continuous_evalSeq hη hW hU hb hX
  simpa using SALayer.continuous_evalSoftmax τ hρ hV hA hff

/-- Softmax evaluation of a fixed-depth transformer family $T$ depends continuously on $\theta$
and $X$ whenever each block's parameters depend continuously on $\theta$. -/
theorem Transformer.continuous_evalSoftmax {Θ : Type*} [TopologicalSpace Θ] {d d' n : ℕ}
    (L : ℕ) (τ : ℝ) {T : Θ → Transformer d d'} {X : Θ → TokenSeq d n}
    (hL : ∀ θ : Θ, (T θ).length = L)
    (hη : ∀ k : Fin L, Continuous fun θ ↦ ((T θ)[k.val]'(by rw [hL θ]; exact k.isLt)).ff.η)
    (hW : ∀ k : Fin L, Continuous fun θ ↦ ((T θ)[k.val]'(by rw [hL θ]; exact k.isLt)).ff.W)
    (hU : ∀ k : Fin L, Continuous fun θ ↦ ((T θ)[k.val]'(by rw [hL θ]; exact k.isLt)).ff.U)
    (hb : ∀ k : Fin L, Continuous fun θ ↦ ((T θ)[k.val]'(by rw [hL θ]; exact k.isLt)).ff.b)
    (hρ : ∀ k : Fin L, Continuous fun θ ↦ ((T θ)[k.val]'(by rw [hL θ]; exact k.isLt)).sa.ρ)
    (hV : ∀ k : Fin L, Continuous fun θ ↦ ((T θ)[k.val]'(by rw [hL θ]; exact k.isLt)).sa.V)
    (hA : ∀ k : Fin L, Continuous fun θ ↦ ((T θ)[k.val]'(by rw [hL θ]; exact k.isLt)).sa.A)
    (hX : Continuous X) :
    Continuous fun θ ↦ (T θ).evalSoftmax τ (X θ) := by
  induction L generalizing T X with
  | zero =>
    have hnil : ∀ θ, T θ = [] := fun θ ↦ List.length_eq_zero_iff.mp (hL θ)
    simpa [hnil, Transformer.evalSoftmax_nil] using hX
  | succ L ih =>
    have hcons : ∀ θ : Θ, (T θ).evalSoftmax τ (X θ) = Transformer.evalSoftmax τ (T θ).tail
        (((T θ)[0]'(by rw [hL θ]; exact Nat.zero_lt_succ L)).evalSoftmax τ (X θ)) := by
      intro θ
      have hne : T θ ≠ [] := List.ne_nil_of_length_eq_add_one (hL θ)
      conv_lhs => rw [← List.cons_head_tail hne, Transformer.evalSoftmax_cons]
      rw [List.head_eq_getElem]
    simp_rw [hcons]
    have hhead : Continuous fun θ ↦
        ((T θ)[0]'(by rw [hL θ]; exact Nat.zero_lt_succ L)).evalSoftmax τ (X θ) :=
      TransformerBlock.continuous_evalSoftmax τ (hη 0) (hW 0) (hU 0) (hb 0)
        (hρ 0) (hV 0) (hA 0) hX
    have hL' : ∀ θ : Θ, (T θ).tail.length = L := fun θ ↦ by simp [hL θ]
    have hget : ∀ (k : Fin L) (θ : Θ),
        (T θ).tail[k.val]'(by rw [hL' θ]; exact k.isLt) =
          (T θ)[k.succ.val]'(by rw [hL θ]; exact k.succ.isLt) := fun k θ ↦ by simp
    refine ih hL' (fun k ↦ by simpa only [hget k] using hη k.succ)
      (fun k ↦ by simpa only [hget k] using hW k.succ)
      (fun k ↦ by simpa only [hget k] using hU k.succ)
      (fun k ↦ by simpa only [hget k] using hb k.succ)
      (fun k ↦ by simpa only [hget k] using hρ k.succ)
      (fun k ↦ by simpa only [hget k] using hV k.succ)
      (fun k ↦ by simpa only [hget k] using hA k.succ) hhead

/-- Any fixed-depth transformer parameterized affinely over `Token P` yields a continuous map
$\theta \mapsto T(\theta)^\tau(X)$ for every input sequence $X$. -/
theorem Transformer.continuous_evalSoftmax_of_affine {d d' n P : ℕ} (L : ℕ) (τ : ℝ)
    (T : Token P → Transformer d d') (X : TokenSeq d n)
    (hL : ∀ θ : Token P, (T θ).length = L)
    (hη : ∀ k : Fin L, ∃ a : Token P →ᵃ[ℝ] ℝ,
      ∀ θ, ((T θ)[k.val]'(by rw [hL θ]; exact k.isLt)).ff.η = a θ)
    (hW : ∀ k : Fin L, ∀ i : Fin d, ∀ j : Fin d', ∃ a : Token P →ᵃ[ℝ] ℝ,
      ∀ θ, ((T θ)[k.val]'(by rw [hL θ]; exact k.isLt)).ff.W i j = a θ)
    (hU : ∀ k : Fin L, ∀ j : Fin d', ∀ i : Fin d, ∃ a : Token P →ᵃ[ℝ] ℝ,
      ∀ θ, ((T θ)[k.val]'(by rw [hL θ]; exact k.isLt)).ff.U j i = a θ)
    (hb : ∀ k : Fin L, ∀ j : Fin d', ∃ a : Token P →ᵃ[ℝ] ℝ,
      ∀ θ, ((T θ)[k.val]'(by rw [hL θ]; exact k.isLt)).ff.b.ofLp j = a θ)
    (hρ : ∀ k : Fin L, ∃ a : Token P →ᵃ[ℝ] ℝ,
      ∀ θ, ((T θ)[k.val]'(by rw [hL θ]; exact k.isLt)).sa.ρ = a θ)
    (hV : ∀ k : Fin L, ∀ i j : Fin d, ∃ a : Token P →ᵃ[ℝ] ℝ,
      ∀ θ, ((T θ)[k.val]'(by rw [hL θ]; exact k.isLt)).sa.V i j = a θ)
    (hA : ∀ k : Fin L, ∀ i j : Fin d, ∃ a : Token P →ᵃ[ℝ] ℝ,
      ∀ θ, ((T θ)[k.val]'(by rw [hL θ]; exact k.isLt)).sa.A i j = a θ) :
    Continuous fun θ : Token P ↦ (T θ).evalSoftmax τ X := by
  refine Transformer.continuous_evalSoftmax L τ hL ?_ ?_ ?_ ?_ ?_ ?_ ?_ continuous_const
  · intro k; rcases hη k with ⟨a, ha⟩
    simpa [funext ha] using a.continuous_of_finiteDimensional
  · intro k; refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    rcases hW k i j with ⟨a, ha⟩; simpa [funext ha] using a.continuous_of_finiteDimensional
  · intro k; refine continuous_pi fun j ↦ continuous_pi fun i ↦ ?_
    rcases hU k j i with ⟨a, ha⟩; simpa [funext ha] using a.continuous_of_finiteDimensional
  · intro k
    have hto : Continuous fun θ : Token P ↦
        WithLp.toLp 2 (fun j : Fin d' ↦
          ((T θ)[k.val]'(by rw [hL θ]; exact k.isLt)).ff.b.ofLp j) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
      rcases hb k j with ⟨a, ha⟩; simpa [funext ha] using a.continuous_of_finiteDimensional
    simpa using hto
  · intro k; rcases hρ k with ⟨a, ha⟩
    simpa [funext ha] using a.continuous_of_finiteDimensional
  · intro k; refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    rcases hV k i j with ⟨a, ha⟩; simpa [funext ha] using a.continuous_of_finiteDimensional
  · intro k; refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    rcases hA k i j with ⟨a, ha⟩; simpa [funext ha] using a.continuous_of_finiteDimensional

/-- Number of real scalar coordinates per transformer block in dimension $d$ and width $d'$. -/
def blockParamDim (d d' : ℕ) : ℕ :=
  1 + d * d' + d' * d + d' + 1 + d * d + d * d

/-- Equivalence indexing the scalar parameter coordinates of a single transformer block. -/
noncomputable def blockIndexEquiv (d d' : ℕ) :
    (Fin 1 ⊕ (Fin d × Fin d') ⊕ (Fin d' × Fin d) ⊕ Fin d' ⊕
      Fin 1 ⊕ (Fin d × Fin d) ⊕ (Fin d × Fin d)) ≃ Fin (blockParamDim d d') :=
  let eW := finProdFinEquiv (m := d) (n := d')
  let eU := finProdFinEquiv (m := d') (n := d)
  let eV := finProdFinEquiv (m := d) (n := d)
  let eA := finProdFinEquiv (m := d) (n := d)
  let e1 := (Equiv.refl (Fin 1)).sumCongr (eW.sumCongr (eU.sumCongr
    ((Equiv.refl (Fin d')).sumCongr ((Equiv.refl (Fin 1)).sumCongr (eV.sumCongr eA)))))
  let f6 : Fin (d * d) ⊕ Fin (d * d) ≃ Fin (d * d + d * d) := finSumFinEquiv
  let f5 : Fin 1 ⊕ Fin (d * d + d * d) ≃ Fin (1 + (d * d + d * d)) := finSumFinEquiv
  let f4 : Fin d' ⊕ Fin (1 + (d * d + d * d)) ≃ Fin (d' + (1 + (d * d + d * d))) :=
    finSumFinEquiv
  let f3 : Fin (d' * d) ⊕ Fin (d' + (1 + (d * d + d * d))) ≃
      Fin (d' * d + (d' + (1 + (d * d + d * d)))) := finSumFinEquiv
  let f2 : Fin (d * d') ⊕ Fin (d' * d + (d' + (1 + (d * d + d * d)))) ≃
      Fin (d * d' + (d' * d + (d' + (1 + (d * d + d * d))))) := finSumFinEquiv
  let f1 : Fin 1 ⊕ Fin (d * d' + (d' * d + (d' + (1 + (d * d + d * d))))) ≃
      Fin (blockParamDim d d') :=
    finSumFinEquiv.trans (finCongr (by simp [blockParamDim, add_assoc]))
  e1.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
      (Equiv.sumCongr (Equiv.refl _) f6 |>.trans f5) |>.trans f4) |>.trans f3) |>.trans f2)
    |>.trans f1)

/-- Equivalence between `TransformerBlock d d'` and flattened block parameter vectors. -/
noncomputable def blockParamEquiv (d d' : ℕ) :
    TransformerBlock d d' ≃ (Fin (blockParamDim d d') → ℝ) where
  toFun B idx := match (blockIndexEquiv d d').symm idx with
    | Sum.inl _ => B.ff.η
    | Sum.inr (Sum.inl (i, j)) => B.ff.W i j
    | Sum.inr (Sum.inr (Sum.inl (j, i))) => B.ff.U j i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => B.ff.b.ofLp j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => B.sa.ρ
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))) => B.sa.V i j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))))) => B.sa.A i j
  invFun v :=
    let e := blockIndexEquiv d d'
    { ff :=
        { η := v (e (Sum.inl 0))
          W := Matrix.of fun i j ↦ v (e (Sum.inr (Sum.inl (i, j))))
          U := Matrix.of fun j i ↦ v (e (Sum.inr (Sum.inr (Sum.inl (j, i)))))
          b := WithLp.toLp 2 fun j ↦ v (e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) }
      sa :=
        { ρ := v (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))))))
          V := Matrix.of fun i j ↦
            v (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))))))
          A := Matrix.of fun i j ↦
            v (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))))))) } }
  left_inv B := by ext <;> simp
  right_inv v := by
    funext idx
    obtain ⟨s, rfl⟩ := (blockIndexEquiv d d').surjective idx
    rcases s with i0 | ⟨i, j⟩ | ⟨j, i⟩ | j | i0 | ⟨i, j⟩ | ⟨i, j⟩
    · simp [Fin.eq_zero i0]
    · simp
    · simp
    · simp
    · simp [Fin.eq_zero i0]
    · simp
    · simp

/-- Canonical coordinate decoding of a parameter vector $\theta \in \mathbb{R}^{L \cdot B}$ into
a length-$L$ transformer of dimension $d$ and feed-forward width $d'$. -/
noncomputable def decodeTransformer (d d' L : ℕ)
    (θ : Token (L * blockParamDim d d')) : Transformer d d' :=
  List.ofFn fun k : Fin L ↦
    (blockParamEquiv d d').symm fun idx ↦ θ.ofLp (finProdFinEquiv (k, idx))

/-- Every length-$L$ transformer arises from a parameter vector under `decodeTransformer`. -/
theorem decodeTransformer_surjective {d d' L : ℕ} (T : Transformer d d') (hL : T.length = L) :
    ∃ θ : Token (L * blockParamDim d d'), decodeTransformer d d' L θ = T := by
  let θ : Token (L * blockParamDim d d') :=
    WithLp.toLp 2 fun p : Fin (L * blockParamDim d d') ↦
      let ki := finProdFinEquiv.symm p
      blockParamEquiv d d' (T[ki.1.val]'(by rw [hL]; exact ki.1.isLt)) ki.2
  refine ⟨θ, List.ext_getElem (by simp [decodeTransformer, hL]) fun i hi₁ hi₂ ↦ ?_⟩
  have hi' : i < L := by simpa [decodeTransformer] using hi₁
  have hv : (fun idx ↦ θ.ofLp (finProdFinEquiv (⟨i, hi'⟩, idx))) =
      blockParamEquiv d d' (T[i]'hi₂) := by
    funext idx; simp [θ]
  simp only [decodeTransformer, List.getElem_ofFn, hv, Equiv.symm_apply_apply]

/-- Softmax evaluation of the canonical coordinate decoding `decodeTransformer d d' L` depends
continuously on the parameter vector $\theta \in \mathbb{R}^{L \cdot B}$ for every input
sequence $X$. -/
theorem continuous_evalSoftmax_decodeTransformer {d d' L n : ℕ} (τ : ℝ) (X : TokenSeq d n) :
    Continuous fun θ : Token (L * blockParamDim d d') ↦
      (decodeTransformer d d' L θ).evalSoftmax τ X := by
  have hL : ∀ θ : Token (L * blockParamDim d d'), (decodeTransformer d d' L θ).length = L :=
    fun θ ↦ by simp [decodeTransformer]
  have hcoord : ∀ idx : Fin (L * blockParamDim d d'),
      Continuous fun θ : Token (L * blockParamDim d d') ↦ θ.ofLp idx := fun idx ↦
    (continuous_apply idx).comp (PiLp.continuous_ofLp 2 _)
  refine Transformer.continuous_evalSoftmax L τ hL ?_ ?_ ?_ ?_ ?_ ?_ ?_ continuous_const
  · intro k
    simp only [decodeTransformer, List.getElem_ofFn, Fin.eta, blockParamEquiv,
      Equiv.coe_fn_symm_mk]
    exact hcoord _
  · intro k
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [decodeTransformer, List.getElem_ofFn, Fin.eta, blockParamEquiv,
      Equiv.coe_fn_symm_mk, Matrix.of_apply]
    exact hcoord _
  · intro k
    refine continuous_pi fun j ↦ continuous_pi fun i ↦ ?_
    simp only [decodeTransformer, List.getElem_ofFn, Fin.eta, blockParamEquiv,
      Equiv.coe_fn_symm_mk, Matrix.of_apply]
    exact hcoord _
  · intro k
    refine Continuous.congr ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      hcoord (finProdFinEquiv (k, blockIndexEquiv d d'
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))))) fun θ ↦ ?_
    simp [decodeTransformer, blockParamEquiv]
  · intro k
    simp only [decodeTransformer, List.getElem_ofFn, Fin.eta, blockParamEquiv,
      Equiv.coe_fn_symm_mk]
    exact hcoord _
  · intro k
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [decodeTransformer, List.getElem_ofFn, Fin.eta, blockParamEquiv,
      Equiv.coe_fn_symm_mk, Matrix.of_apply]
    exact hcoord _
  · intro k
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [decodeTransformer, List.getElem_ofFn, Fin.eta, blockParamEquiv,
      Equiv.coe_fn_symm_mk, Matrix.of_apply]
    exact hcoord _

/-- Number of real scalar coordinates per low-rank/scalar transformer block in dimension $d$ and
width $d'$: $(\eta, W, U, b, \rho, \alpha, \xi, v)$ with $V = \alpha I_d$ and
$A = \xi I_d + v v^\top$. -/
def lowRankBlockParamDim (d d' : ℕ) : ℕ :=
  2 * d * d' + d' + d + 4

/-- Equivalence indexing the `lowRankBlockParamDim d d'` scalar coordinates of a low-rank/scalar
transformer block. -/
noncomputable def lowRankBlockIndexEquiv (d d' : ℕ) :
    (Fin 1 ⊕ (Fin d × Fin d') ⊕ (Fin d' × Fin d) ⊕ Fin d' ⊕
      Fin 1 ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin d) ≃ Fin (lowRankBlockParamDim d d') :=
  let eW := finProdFinEquiv (m := d) (n := d')
  let eU := finProdFinEquiv (m := d') (n := d)
  let e1 := (Equiv.refl (Fin 1)).sumCongr (eW.sumCongr (eU.sumCongr
    ((Equiv.refl (Fin d')).sumCongr ((Equiv.refl (Fin 1)).sumCongr
      ((Equiv.refl (Fin 1)).sumCongr ((Equiv.refl (Fin 1)).sumCongr (Equiv.refl (Fin d))))))))
  let f7 : Fin 1 ⊕ Fin d ≃ Fin (1 + d) := finSumFinEquiv
  let f6 : Fin 1 ⊕ Fin (1 + d) ≃ Fin (1 + (1 + d)) := finSumFinEquiv
  let f5 : Fin 1 ⊕ Fin (1 + (1 + d)) ≃ Fin (1 + (1 + (1 + d))) := finSumFinEquiv
  let f4 : Fin d' ⊕ Fin (1 + (1 + (1 + d))) ≃ Fin (d' + (1 + (1 + (1 + d)))) := finSumFinEquiv
  let f3 : Fin (d' * d) ⊕ Fin (d' + (1 + (1 + (1 + d)))) ≃
      Fin (d' * d + (d' + (1 + (1 + (1 + d))))) := finSumFinEquiv
  let f2 : Fin (d * d') ⊕ Fin (d' * d + (d' + (1 + (1 + (1 + d))))) ≃
      Fin (d * d' + (d' * d + (d' + (1 + (1 + (1 + d)))))) := finSumFinEquiv
  let f1 : Fin 1 ⊕ Fin (d * d' + (d' * d + (d' + (1 + (1 + (1 + d)))))) ≃
      Fin (lowRankBlockParamDim d d') :=
    finSumFinEquiv.trans (finCongr (by simp [lowRankBlockParamDim]; ring))
  e1.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) f7 |>.trans f6)
        |>.trans f5) |>.trans f4) |>.trans f3) |>.trans f2) |>.trans f1)

/-- Decode a low-rank/scalar block coordinate vector into a `TransformerBlock d d'` with
$V = \alpha I_d$ and $A = \xi I_d + v v^\top$. -/
noncomputable def decodeLowRankBlock (d d' : ℕ)
    (v : Fin (lowRankBlockParamDim d d') → ℝ) : TransformerBlock d d' :=
  let e := lowRankBlockIndexEquiv d d'
  let α : ℝ := v (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))))))
  let ξ : ℝ := v (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))))))))
  let u : Token d := WithLp.toLp 2 fun i ↦
    v (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))))
  { ff :=
      { η := v (e (Sum.inl 0))
        W := Matrix.of fun i j ↦ v (e (Sum.inr (Sum.inl (i, j))))
        U := Matrix.of fun j i ↦ v (e (Sum.inr (Sum.inr (Sum.inl (j, i)))))
        b := WithLp.toLp 2 fun j ↦ v (e (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) }
    sa :=
      { ρ := v (e (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))))))
        V := α • (1 : Matrix (Fin d) (Fin d) ℝ)
        A := ξ • (1 : Matrix (Fin d) (Fin d) ℝ) + rankOneMat u u } }

/-- Canonical low-rank/scalar coordinate decoding of a parameter vector
$\theta \in \mathbb{R}^{L \cdot (2 d d' + d' + d + 4)}$ into a length-$L$ transformer. -/
noncomputable def decodeLowRankTransformer (d d' L : ℕ)
    (θ : Token (L * lowRankBlockParamDim d d')) : Transformer d d' :=
  List.ofFn fun k : Fin L ↦
    decodeLowRankBlock d d' fun idx ↦ θ.ofLp (finProdFinEquiv (k, idx))

/-- For any transformer `T` of length `L`, `L * lowRankBlockParamDim d d'` equals
`Transformer.effectiveParamCount d d' T`. -/
theorem effectiveParamCount_eq_mul_lowRankBlockParamDim {d d' L : ℕ}
    {T : Transformer d d'} (hL : T.length = L) :
    Transformer.effectiveParamCount d d' T = L * lowRankBlockParamDim d d' := by
  rw [Transformer.effectiveParamCount_def, lowRankBlockParamDim, hL, Nat.mul_comm]

private lemma exists_coord_decodeLowRankBlock_of_isLowRankOrScalar {d d' : ℕ}
    (B : TransformerBlock d d') (hB : B.IsLowRankOrScalar) :
    ∃ v : Fin (lowRankBlockParamDim d d') → ℝ, decodeLowRankBlock d d' v = B := by
  classical
  rcases hB with ⟨⟨α, hV⟩, hA⟩
  have hA' : ∃ (ξ : ℝ) (u : Token d),
      B.sa.A = ξ • (1 : Matrix (Fin d) (Fin d) ℝ) + rankOneMat u u := by
    rcases hA with ⟨ξ, hξ⟩ | ⟨u, hu⟩
    · refine ⟨ξ, 0, ?_⟩
      ext i j; simp [hξ]
    · refine ⟨0, u, ?_⟩
      simp [hu]
  rcases hA' with ⟨ξ, u, hA_eq⟩
  let v : Fin (lowRankBlockParamDim d d') → ℝ := fun idx ↦
    match (lowRankBlockIndexEquiv d d').symm idx with
    | Sum.inl _ => B.ff.η
    | Sum.inr (Sum.inl (i, j)) => B.ff.W i j
    | Sum.inr (Sum.inr (Sum.inl (j, i))) => B.ff.U j i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => B.ff.b.ofLp j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => B.sa.ρ
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => α
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))))) => ξ
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) => u.ofLp i
  refine ⟨v, ?_⟩
  ext i j
  · simp [decodeLowRankBlock, v]
  · simp [decodeLowRankBlock, v]
  · simp [decodeLowRankBlock, v]
  · simp [decodeLowRankBlock, v]
  · simp [decodeLowRankBlock, v]
  · simp [decodeLowRankBlock, v, hV]
  · simp [decodeLowRankBlock, v, hA_eq]

/-- Every low-rank/scalar transformer `T` of length `L` is realized by a real parameter vector
$\theta \in \mathbb{R}^{L \cdot (2 d d' + d' + d + 4)}$ under `decodeLowRankTransformer`. -/
theorem exists_param_decodeLowRankTransformer_of_isLowRankOrScalar {d d' L : ℕ}
    (T : Transformer d d') (hL : T.length = L) (hT : T.IsLowRankOrScalar) :
    ∃ θ : Token (L * lowRankBlockParamDim d d'), decodeLowRankTransformer d d' L θ = T := by
  have hex : ∀ k : Fin L,
      ∃ v : Fin (lowRankBlockParamDim d d') → ℝ,
        decodeLowRankBlock d d' v = T[k.val]'(by rw [hL]; exact k.isLt) := fun k ↦
    exists_coord_decodeLowRankBlock_of_isLowRankOrScalar _ (hT _ (List.getElem_mem _))
  choose v hv using hex
  let θ : Token (L * lowRankBlockParamDim d d') :=
    WithLp.toLp 2 fun p : Fin (L * lowRankBlockParamDim d d') ↦
      let ki := finProdFinEquiv.symm p
      v ki.1 ki.2
  refine ⟨θ, List.ext_getElem (by simp [decodeLowRankTransformer, hL]) fun i hi₁ hi₂ ↦ ?_⟩
  have hi' : i < L := by simpa [decodeLowRankTransformer] using hi₁
  have hcoord : (fun idx ↦ θ.ofLp (finProdFinEquiv (⟨i, hi'⟩, idx))) = v ⟨i, hi'⟩ := by
    funext idx; simp [θ]
  simp only [decodeLowRankTransformer, List.getElem_ofFn, hcoord]
  exact hv ⟨i, hi'⟩

/-- Softmax evaluation of the low-rank/scalar coordinate decoding `decodeLowRankTransformer d d' L`
depends continuously on the parameter vector $\theta \in \mathbb{R}^{L \cdot (2 d d' + d' + d + 4)}$
for every input sequence $X$. -/
theorem continuous_evalSoftmax_decodeLowRankTransformer {d d' L n : ℕ} (τ : ℝ)
    (X : TokenSeq d n) :
    Continuous fun θ : Token (L * lowRankBlockParamDim d d') ↦
      (decodeLowRankTransformer d d' L θ).evalSoftmax τ X := by
  have hL : ∀ θ : Token (L * lowRankBlockParamDim d d'),
      (decodeLowRankTransformer d d' L θ).length = L := fun _ ↦ by
    simp [decodeLowRankTransformer]
  have hcoord : ∀ idx : Fin (L * lowRankBlockParamDim d d'),
      Continuous fun θ : Token (L * lowRankBlockParamDim d d') ↦ θ.ofLp idx := fun idx ↦
    (continuous_apply idx).comp (PiLp.continuous_ofLp 2 _)
  refine Transformer.continuous_evalSoftmax L τ hL ?_ ?_ ?_ ?_ ?_ ?_ ?_ continuous_const
  · intro k
    simp only [decodeLowRankTransformer, List.getElem_ofFn, Fin.eta, decodeLowRankBlock]
    exact hcoord _
  · intro k
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [decodeLowRankTransformer, List.getElem_ofFn, Fin.eta, decodeLowRankBlock,
      Matrix.of_apply]
    exact hcoord _
  · intro k
    refine continuous_pi fun j ↦ continuous_pi fun i ↦ ?_
    simp only [decodeLowRankTransformer, List.getElem_ofFn, Fin.eta, decodeLowRankBlock,
      Matrix.of_apply]
    exact hcoord _
  · intro k
    refine Continuous.congr ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      hcoord (finProdFinEquiv (k, lowRankBlockIndexEquiv d d'
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))))) fun θ ↦ ?_
    simp [decodeLowRankTransformer, decodeLowRankBlock]
  · intro k
    simp only [decodeLowRankTransformer, List.getElem_ofFn, Fin.eta, decodeLowRankBlock]
    exact hcoord _
  · intro k
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [decodeLowRankTransformer, List.getElem_ofFn, Fin.eta, decodeLowRankBlock,
      Matrix.smul_apply, smul_eq_mul]
    exact (hcoord _).mul continuous_const
  · intro k
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [decodeLowRankTransformer, List.getElem_ofFn, Fin.eta, decodeLowRankBlock,
      Matrix.add_apply, Matrix.smul_apply, rankOneMat_apply, smul_eq_mul]
    exact ((hcoord _).mul continuous_const).add ((hcoord _).mul (hcoord _))

/-! ### Section 2: Tikhonov Objective and Interpolating Parameter Set -/

/-- The set of parameters $\theta \in \mathbb{R}^P$ such that the parameterized softmax
transformer $T_\theta^\tau$ exactly interpolates every sequence pair in the dataset $D$. -/
def interpolatingParamSet {d d' N P : ℕ} {n m : Fin N → ℕ} (D : SeqDataset d N n m)
    (T : Token P → Transformer d d') (τ : ℝ) : Set (Token P) :=
  {θ : Token P | ∀ j : Fin N,
    Set.range ((T θ).evalSoftmax τ (D.inputs j)) = Set.range (D.outputs j)}

/-- Definitional unfolding of `interpolatingParamSet`. -/
theorem interpolatingParamSet_def {d d' N P : ℕ} {n m : Fin N → ℕ} (D : SeqDataset d N n m)
    (T : Token P → Transformer d d') (τ : ℝ) :
    interpolatingParamSet D T τ = {θ : Token P | ∀ j : Fin N,
      Set.range ((T θ).evalSoftmax τ (D.inputs j)) = Set.range (D.outputs j)} := rfl

/-- Membership characterization for `interpolatingParamSet`. -/
@[simp] theorem mem_interpolatingParamSet_iff {d d' N P : ℕ} {n m : Fin N → ℕ}
    {D : SeqDataset d N n m} {T : Token P → Transformer d d'} {τ : ℝ} {θ : Token P} :
    θ ∈ interpolatingParamSet D T τ ↔
      ∀ j : Fin N, Set.range ((T θ).evalSoftmax τ (D.inputs j)) = Set.range (D.outputs j) :=
  Iff.rfl

/-- When each dataset map $\theta \mapsto T_\theta^\tau(X^j)$ is continuous, the exact
interpolating parameter set is closed in $\mathbb{R}^P$. -/
theorem isClosed_interpolatingParamSet {d d' N P : ℕ} {n m : Fin N → ℕ}
    {D : SeqDataset d N n m} {T : Token P → Transformer d d'} {τ : ℝ}
    (hT : ∀ j : Fin N, Continuous fun θ ↦ (T θ).evalSoftmax τ (D.inputs j)) :
    IsClosed (interpolatingParamSet D T τ) := by
  have heq : interpolatingParamSet D T τ =
      ⋂ j : Fin N,
        (⋂ i : Fin (n j), ⋃ k : Fin (m j),
          {θ : Token P | (T θ).evalSoftmax τ (D.inputs j) i = D.outputs j k}) ∩
        (⋂ k : Fin (m j), ⋃ i : Fin (n j),
          {θ : Token P | (T θ).evalSoftmax τ (D.inputs j) i = D.outputs j k}) := by
    ext θ
    simp only [mem_interpolatingParamSet_iff, Set.mem_iInter, Set.mem_inter_iff, Set.mem_iUnion,
      Set.mem_ofPred_eq, Set.ext_iff, Set.mem_range]
    refine forall_congr' fun j ↦ ⟨fun h ↦ ⟨fun i ↦ ?_, fun k ↦ ?_⟩, fun ⟨h₁, h₂⟩ y ↦ ?_⟩
    · obtain ⟨k, hk⟩ := (h ((T θ).evalSoftmax τ (D.inputs j) i)).mp ⟨i, rfl⟩; exact ⟨k, hk.symm⟩
    · exact (h (D.outputs j k)).mpr ⟨k, rfl⟩
    · constructor
      · rintro ⟨i, rfl⟩; obtain ⟨k, hk⟩ := h₁ i; exact ⟨k, hk.symm⟩
      · rintro ⟨k, rfl⟩; exact h₂ k
  rw [heq]
  refine isClosed_iInter fun j ↦ IsClosed.inter
    (isClosed_iInter fun i ↦ isClosed_iUnion_of_finite fun _ ↦
      isClosed_singleton.preimage ((continuous_apply i).comp (hT j)))
    (isClosed_iInter fun _ ↦ isClosed_iUnion_of_finite fun i ↦
      isClosed_singleton.preimage ((continuous_apply i).comp (hT j)))

/-- The Tikhonov-regularized training objective
$F_\varepsilon(\theta) = \frac{1}{N} \sum_{j=1}^N f_j(T_\theta^\tau(X^j), Y^j) +
\varepsilon \kappa(\theta)$. -/
noncomputable def tikhonovObjective {d d' N P : ℕ} {n m : Fin N → ℕ} (D : SeqDataset d N n m)
    (T : Token P → Transformer d d') (τ : ℝ)
    (f : ∀ j : Fin N, TokenSeq d (n j) → TokenSeq d (m j) → ℝ)
    (κ : Token P → ℝ) (ε : ℝ) (θ : Token P) : ℝ :=
  (1 / (N : ℝ)) * (∑ j : Fin N, f j ((T θ).evalSoftmax τ (D.inputs j)) (D.outputs j)) +
    ε * κ θ

/-- Definitional unfolding of `tikhonovObjective`. -/
theorem tikhonovObjective_def {d d' N P : ℕ} {n m : Fin N → ℕ} (D : SeqDataset d N n m)
    (T : Token P → Transformer d d') (τ : ℝ)
    (f : ∀ j : Fin N, TokenSeq d (n j) → TokenSeq d (m j) → ℝ)
    (κ : Token P → ℝ) (ε : ℝ) (θ : Token P) :
    tikhonovObjective D T τ f κ ε θ =
      (1 / (N : ℝ)) * (∑ j : Fin N, f j ((T θ).evalSoftmax τ (D.inputs j)) (D.outputs j)) +
        ε * κ θ := rfl

/-- At an interpolating parameter $\theta$, the data-fidelity loss vanishes and
$F_\varepsilon(\theta) = \varepsilon \kappa(\theta)$. -/
theorem tikhonovObjective_of_mem_interpolatingParamSet {d d' N P : ℕ} {n m : Fin N → ℕ}
    {D : SeqDataset d N n m} {T : Token P → Transformer d d'} {τ : ℝ}
    {f : ∀ j : Fin N, TokenSeq d (n j) → TokenSeq d (m j) → ℝ}
    {κ : Token P → ℝ} {ε : ℝ} {θ : Token P}
    (hf_zero : ∀ j : Fin N, ∀ Y : TokenSeq d (n j),
      Set.range Y = Set.range (D.outputs j) → f j Y (D.outputs j) = 0)
    (hθ : θ ∈ interpolatingParamSet D T τ) :
    tikhonovObjective D T τ f κ ε θ = ε * κ θ := by
  rw [tikhonovObjective_def]
  have hsum : ∑ j : Fin N, f j ((T θ).evalSoftmax τ (D.inputs j)) (D.outputs j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hf_zero j _ (hθ j)
  rw [hsum, mul_zero, zero_add]

/-- The Tikhonov-regularized training objective is lower semicontinuous when each loss term is
lower semicontinuous, each dataset evaluation is continuous, the regularizer is lower
semicontinuous, and $\varepsilon \ge 0$. -/
theorem lowerSemicontinuous_tikhonovObjective {d d' N P : ℕ} {n m : Fin N → ℕ}
    {D : SeqDataset d N n m} {T : Token P → Transformer d d'} {τ : ℝ}
    {f : ∀ j : Fin N, TokenSeq d (n j) → TokenSeq d (m j) → ℝ}
    {κ : Token P → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hf_lsc : ∀ j : Fin N, LowerSemicontinuous fun Y : TokenSeq d (n j) ↦ f j Y (D.outputs j))
    (hT : ∀ j : Fin N, Continuous fun θ ↦ (T θ).evalSoftmax τ (D.inputs j))
    (hκ_lsc : LowerSemicontinuous κ) :
    LowerSemicontinuous (tikhonovObjective D T τ f κ ε) := by
  have hsum : LowerSemicontinuous fun θ : Token P ↦
      ∑ j : Fin N, f j ((T θ).evalSoftmax τ (D.inputs j)) (D.outputs j) :=
    lowerSemicontinuous_sum fun j _ ↦ (hf_lsc j).comp (hT j)
  have hloss : LowerSemicontinuous fun θ : Token P ↦
      (1 / (N : ℝ)) * ∑ j : Fin N, f j ((T θ).evalSoftmax τ (D.inputs j)) (D.outputs j) :=
    (continuous_const_mul (1 / (N : ℝ))).comp_lowerSemicontinuous hsum
      fun _ _ h ↦ mul_le_mul_of_nonneg_left h (by positivity)
  have hreg : LowerSemicontinuous fun θ : Token P ↦ ε * κ θ :=
    (continuous_const_mul ε).comp_lowerSemicontinuous hκ_lsc
      fun _ _ h ↦ mul_le_mul_of_nonneg_left h hε
  have hfun : tikhonovObjective D T τ f κ ε = fun θ : Token P ↦
      (1 / (N : ℝ)) * ∑ j : Fin N, f j ((T θ).evalSoftmax τ (D.inputs j)) (D.outputs j) +
        ε * κ θ := funext fun _ ↦ rfl
  rw [hfun]
  exact hloss.add hreg

/-- A lower semicontinuous, coercive function on `Token P` has compact sublevel sets. -/
theorem isCompact_sublevel_of_tendsto_cocompact {P : ℕ} {κ : Token P → ℝ}
    (hκ_lsc : LowerSemicontinuous κ)
    (hκ_coercive : Filter.Tendsto κ (Filter.cocompact (Token P)) Filter.atTop) (c : ℝ) :
    IsCompact {θ : Token P | κ θ ≤ c} := by
  rcases Filter.mem_cocompact'.mp (hκ_coercive (Filter.Ici_mem_atTop (c + 1))) with
    ⟨K, hK_compact, hK_sub⟩
  refine hK_compact.of_isClosed_subset (hκ_lsc.isClosed_preimage c) fun θ hθ ↦ hK_sub ?_
  change ¬ c + 1 ≤ κ θ
  linarith [Set.mem_ofPred_eq.mp hθ]

/-- If all sublevel sets of $\kappa$ on `Token P` are compact, then $\kappa$ is coercive along
the cocompact filter. -/
theorem tendsto_cocompact_of_isCompact_sublevel {P : ℕ} {κ : Token P → ℝ}
    (hκ_sub : ∀ c : ℝ, IsCompact {θ : Token P | κ θ ≤ c}) :
    Filter.Tendsto κ (Filter.cocompact (Token P)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro c
  filter_upwards [(hκ_sub c).compl_mem_cocompact] with θ hθ
  change ¬ κ θ ≤ c at hθ
  exact le_of_not_ge hθ

/-- Coercivity along the cocompact filter on `Token P` is equivalent to $\kappa(\theta) \to
\infty$ as $\|\theta\| \to \infty$. -/
theorem tendsto_cocompact_iff_forall_norm_le {P : ℕ} {κ : Token P → ℝ} :
    Filter.Tendsto κ (Filter.cocompact (Token P)) Filter.atTop ↔
      ∀ M : ℝ, ∃ R : ℝ, ∀ θ : Token P, R ≤ ‖θ‖ → M ≤ κ θ := by
  rw [Filter.tendsto_atTop]
  constructor
  · intro h M
    rcases Metric.closedBall_compl_subset_of_mem_cocompact (h M) (0 : Token P) with ⟨r, hr⟩
    refine ⟨r + 1, fun θ hθ ↦ hr ?_⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    linarith
  · intro h M
    rcases h M with ⟨R, hR⟩
    refine Metric.mem_cocompact_of_closedBall_compl_subset (0 : Token P) ⟨R, fun θ hθ ↦ ?_⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hθ
    exact hR θ hθ.le

/-- Existence of an unconstrained global minimizer $\theta_\varepsilon^\star$ for the
Tikhonov-regularized training objective $F_\varepsilon$ when $\varepsilon > 0$. -/
theorem exists_isMinOn_tikhonovObjective {d d' N P : ℕ} {n m : Fin N → ℕ}
    (D : SeqDataset d N n m) (T : Token P → Transformer d d') (τ : ℝ)
    (f : ∀ j : Fin N, TokenSeq d (n j) → TokenSeq d (m j) → ℝ)
    (κ : Token P → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hf_nonneg : ∀ j : Fin N, ∀ Y : TokenSeq d (n j), 0 ≤ f j Y (D.outputs j))
    (hf_lsc : ∀ j : Fin N, LowerSemicontinuous fun Y : TokenSeq d (n j) ↦ f j Y (D.outputs j))
    (hT : ∀ j : Fin N, Continuous fun θ ↦ (T θ).evalSoftmax τ (D.inputs j))
    (hκ_lsc : LowerSemicontinuous κ)
    (hκ_sub : ∀ c : ℝ, IsCompact {θ : Token P | κ θ ≤ c}) :
    ∃ θStar : Token P, IsMinOn (tikhonovObjective D T τ f κ ε) Set.univ θStar := by
  let F := tikhonovObjective D T τ f κ ε
  have hF_lsc : LowerSemicontinuous F :=
    lowerSemicontinuous_tikhonovObjective hε.le hf_lsc hT hκ_lsc
  let S : Set (Token P) := {θ : Token P | F θ ≤ F 0}
  have hS_ne : S.Nonempty := ⟨0, show F 0 ≤ F 0 from le_rfl⟩
  have hS_sub : S ⊆ {θ : Token P | κ θ ≤ F 0 / ε} := by
    intro θ hθ
    have hloss : 0 ≤ (1 / (N : ℝ)) *
        ∑ j : Fin N, f j ((T θ).evalSoftmax τ (D.inputs j)) (D.outputs j) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hf_nonneg j _)
    have hθ' : F θ ≤ F 0 := hθ
    rw [show F θ = (1 / (N : ℝ)) *
        ∑ j : Fin N, f j ((T θ).evalSoftmax τ (D.inputs j)) (D.outputs j) + ε * κ θ from rfl]
      at hθ'
    exact (le_div_iff₀' hε).mpr (by linarith)
  have hS_compact : IsCompact S :=
    (hκ_sub (F 0 / ε)).of_isClosed_subset (hF_lsc.isClosed_preimage (F 0)) hS_sub
  obtain ⟨θStar, _, hθStar_min⟩ :=
    (hF_lsc.lowerSemicontinuousOn S).exists_isMinOn hS_ne hS_compact
  refine ⟨θStar, fun θ _ ↦ ?_⟩
  by_cases hθ : θ ∈ S
  · exact hθStar_min hθ
  · exact le_trans (hθStar_min (show F 0 ≤ F 0 from le_rfl)) (le_of_lt (not_le.mp hθ))

/-- Coercive-only counterpart of `exists_isMinOn_tikhonovObjective`: when
$\kappa : \mathbb{R}^P \to \mathbb{R}$ is lower semicontinuous and coercive
($\lim_{\|\theta\| \to \infty} \kappa(\theta) = \infty$), the Tikhonov-regularized objective
$F_\varepsilon$ attains a global minimum on $\mathbb{R}^P$ for every $\varepsilon > 0$. -/
theorem exists_isMinOn_tikhonovObjective_of_coercive {d d' N P : ℕ} {n m : Fin N → ℕ}
    (D : SeqDataset d N n m) (T : Token P → Transformer d d') (τ : ℝ)
    (f : ∀ j : Fin N, TokenSeq d (n j) → TokenSeq d (m j) → ℝ)
    (κ : Token P → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hf_nonneg : ∀ j : Fin N, ∀ Y : TokenSeq d (n j), 0 ≤ f j Y (D.outputs j))
    (hf_lsc : ∀ j : Fin N, LowerSemicontinuous fun Y : TokenSeq d (n j) ↦ f j Y (D.outputs j))
    (hT : ∀ j : Fin N, Continuous fun θ ↦ (T θ).evalSoftmax τ (D.inputs j))
    (hκ_lsc : LowerSemicontinuous κ)
    (hκ_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ θ : Token P, R ≤ ‖θ‖ → M ≤ κ θ) :
    ∃ θStar : Token P, IsMinOn (tikhonovObjective D T τ f κ ε) Set.univ θStar :=
  exists_isMinOn_tikhonovObjective D T τ f κ ε hε hf_nonneg hf_lsc hT hκ_lsc
    (isCompact_sublevel_of_tendsto_cocompact hκ_lsc
      (tendsto_cocompact_iff_forall_norm_le.mpr hκ_coercive))

/-! ### Section 2 (Proposition 2.1): Tikhonov Regularization Convergence -/

/-- Part (i) of Tikhonov regularization convergence: if the interpolating parameter set is
nonempty, then there exists an interpolating parameter $\theta_0^\star$ minimizing $\kappa$ over
the interpolating parameter set. -/
theorem exists_isMinOn_interpolatingParamSet {d d' N P : ℕ} {n m : Fin N → ℕ}
    {D : SeqDataset d N n m} {T : Token P → Transformer d d'} {τ : ℝ}
    {κ : Token P → ℝ} {θ₀ : Token P}
    (hT : ∀ j : Fin N, Continuous fun θ ↦ (T θ).evalSoftmax τ (D.inputs j))
    (hθ₀ : θ₀ ∈ interpolatingParamSet D T τ)
    (hκ_lsc : LowerSemicontinuous κ)
    (hκ_sub : ∀ c : ℝ, IsCompact {θ : Token P | κ θ ≤ c}) :
    ∃ θ₀Star ∈ interpolatingParamSet D T τ, IsMinOn κ (interpolatingParamSet D T τ) θ₀Star := by
  let S₀ := interpolatingParamSet D T τ
  let K : Set (Token P) := S₀ ∩ {θ : Token P | κ θ ≤ κ θ₀}
  have hK_ne : K.Nonempty := ⟨θ₀, hθ₀, show κ θ₀ ≤ κ θ₀ from le_rfl⟩
  have hK_compact : IsCompact K := (hκ_sub (κ θ₀)).inter_left (isClosed_interpolatingParamSet hT)
  obtain ⟨θ₀Star, hθ₀Star_mem, hθ₀Star_min⟩ :=
    (hκ_lsc.lowerSemicontinuousOn K).exists_isMinOn hK_ne hK_compact
  refine ⟨θ₀Star, hθ₀Star_mem.1, fun θ hθ ↦ ?_⟩
  by_cases hle : κ θ ≤ κ θ₀
  · exact hθ₀Star_min ⟨hθ, hle⟩
  · exact le_trans (hθ₀Star_min ⟨hθ₀, show κ θ₀ ≤ κ θ₀ from le_rfl⟩) (le_of_lt (not_le.mp hle))

/-- Part (ii), objective bound: for any global minimizer $\theta_\varepsilon^\star$ of
$F_\varepsilon$ and any interpolating parameter $\theta_0^\star$, we have
$F_\varepsilon(\theta_\varepsilon^\star) \le \varepsilon \kappa(\theta_0^\star)$. -/
theorem tikhonovObjective_le_mul_min {d d' N P : ℕ} {n m : Fin N → ℕ}
    {D : SeqDataset d N n m} {T : Token P → Transformer d d'} {τ : ℝ}
    {f : ∀ j : Fin N, TokenSeq d (n j) → TokenSeq d (m j) → ℝ}
    {κ : Token P → ℝ} {ε : ℝ} {θStar θ₀Star : Token P}
    (hf_zero : ∀ j : Fin N, ∀ Y : TokenSeq d (n j),
      Set.range Y = Set.range (D.outputs j) → f j Y (D.outputs j) = 0)
    (hmin : IsMinOn (tikhonovObjective D T τ f κ ε) Set.univ θStar)
    (hθ₀Star : θ₀Star ∈ interpolatingParamSet D T τ) :
    tikhonovObjective D T τ f κ ε θStar ≤ ε * κ θ₀Star := by
  have hle : tikhonovObjective D T τ f κ ε θStar ≤ tikhonovObjective D T τ f κ ε θ₀Star :=
    hmin (Set.mem_univ θ₀Star)
  rwa [tikhonovObjective_of_mem_interpolatingParamSet hf_zero hθ₀Star] at hle

/-- Part (ii), regularizer bound: for $\varepsilon > 0$ and nonnegative loss $f$, any global
minimizer $\theta_\varepsilon^\star$ of $F_\varepsilon$ satisfies
$\kappa(\theta_\varepsilon^\star) \le \kappa(\theta_0^\star)$ for any interpolating parameter
$\theta_0^\star$. -/
theorem reg_le_min_of_isMinOn_tikhonovObjective {d d' N P : ℕ} {n m : Fin N → ℕ}
    {D : SeqDataset d N n m} {T : Token P → Transformer d d'} {τ : ℝ}
    {f : ∀ j : Fin N, TokenSeq d (n j) → TokenSeq d (m j) → ℝ}
    {κ : Token P → ℝ} {ε : ℝ} {θStar θ₀Star : Token P} (hε : 0 < ε)
    (hf_nonneg : ∀ j : Fin N, ∀ Y : TokenSeq d (n j), 0 ≤ f j Y (D.outputs j))
    (hf_zero : ∀ j : Fin N, ∀ Y : TokenSeq d (n j),
      Set.range Y = Set.range (D.outputs j) → f j Y (D.outputs j) = 0)
    (hmin : IsMinOn (tikhonovObjective D T τ f κ ε) Set.univ θStar)
    (hθ₀Star : θ₀Star ∈ interpolatingParamSet D T τ) :
    κ θStar ≤ κ θ₀Star := by
  have hobj := tikhonovObjective_le_mul_min hf_zero hmin hθ₀Star
  have hloss : 0 ≤ (1 / (N : ℝ)) *
      ∑ j : Fin N, f j ((T θStar).evalSoftmax τ (D.inputs j)) (D.outputs j) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hf_nonneg j _)
  rw [tikhonovObjective_def] at hobj
  exact le_of_mul_le_mul_left (by linarith) hε

/-- Part (iii) of Tikhonov regularization convergence: any sequence of global minimizers
$\theta_{\varepsilon_k}^\star$ with $\varepsilon_k > 0$ admits a convergent subsequence. -/
theorem exists_subseq_tendsto_of_isMinOn_tikhonovObjective {d d' N P : ℕ} {n m : Fin N → ℕ}
    {D : SeqDataset d N n m} {T : Token P → Transformer d d'} {τ : ℝ}
    {f : ∀ j : Fin N, TokenSeq d (n j) → TokenSeq d (m j) → ℝ}
    {κ : Token P → ℝ} {θ₀Star : Token P} {εSeq : ℕ → ℝ} {θSeq : ℕ → Token P}
    (hf_nonneg : ∀ j : Fin N, ∀ Y : TokenSeq d (n j), 0 ≤ f j Y (D.outputs j))
    (hf_zero : ∀ j : Fin N, ∀ Y : TokenSeq d (n j),
      Set.range Y = Set.range (D.outputs j) → f j Y (D.outputs j) = 0)
    (hθ₀Star : θ₀Star ∈ interpolatingParamSet D T τ)
    (hκ_sub : ∀ c : ℝ, IsCompact {θ : Token P | κ θ ≤ c})
    (hε : ∀ k : ℕ, 0 < εSeq k)
    (hmin : ∀ k : ℕ, IsMinOn (tikhonovObjective D T τ f κ (εSeq k)) Set.univ (θSeq k)) :
    ∃ θLim : Token P, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (θSeq ∘ φ) Filter.atTop (nhds θLim) := by
  have hmem : ∀ k : ℕ, θSeq k ∈ {θ : Token P | κ θ ≤ κ θ₀Star} := fun k ↦
    reg_le_min_of_isMinOn_tikhonovObjective (hε k) hf_nonneg hf_zero (hmin k) hθ₀Star
  obtain ⟨θLim, _, φ, hφ, hlim⟩ := (hκ_sub (κ θ₀Star)).tendsto_subseq hmem
  exact ⟨θLim, φ, hφ, hlim⟩

/-- Part (iv) of Tikhonov regularization convergence: as $\varepsilon_k \to 0^+$, the limit
$\theta^\star$ of any converging subsequence of global minimizers interpolates the dataset and
minimizes $\kappa$ over the interpolating parameter set. -/
theorem isMinOn_interpolatingParamSet_of_tendsto_subseq {d d' N P : ℕ} {n m : Fin N → ℕ}
    [NeZero N] {D : SeqDataset d N n m} {T : Token P → Transformer d d'} {τ : ℝ}
    {f : ∀ j : Fin N, TokenSeq d (n j) → TokenSeq d (m j) → ℝ}
    {κ : Token P → ℝ} {θ₀Star θLim : Token P}
    {εSeq : ℕ → ℝ} {θSeq : ℕ → Token P} {φ : ℕ → ℕ}
    (hf_nonneg : ∀ j : Fin N, ∀ Y : TokenSeq d (n j), 0 ≤ f j Y (D.outputs j))
    (hf_iff : ∀ j : Fin N, ∀ Y : TokenSeq d (n j),
      f j Y (D.outputs j) = 0 ↔ Set.range Y = Set.range (D.outputs j))
    (hf_lsc : ∀ j : Fin N, LowerSemicontinuous fun Y : TokenSeq d (n j) ↦ f j Y (D.outputs j))
    (hT : ∀ j : Fin N, Continuous fun θ ↦ (T θ).evalSoftmax τ (D.inputs j))
    (hκ_nonneg : ∀ θ : Token P, 0 ≤ κ θ) (hκ_lsc : LowerSemicontinuous κ)
    (hθ₀Star_mem : θ₀Star ∈ interpolatingParamSet D T τ)
    (hθ₀Star_min : IsMinOn κ (interpolatingParamSet D T τ) θ₀Star)
    (hε_pos : ∀ k : ℕ, 0 < εSeq k)
    (hε_tendsto : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    (hmin : ∀ k : ℕ, IsMinOn (tikhonovObjective D T τ f κ (εSeq k)) Set.univ (θSeq k))
    (hφ : StrictMono φ)
    (hlim : Filter.Tendsto (θSeq ∘ φ) Filter.atTop (nhds θLim)) :
    θLim ∈ interpolatingParamSet D T τ ∧ IsMinOn κ (interpolatingParamSet D T τ) θLim := by
  have hf_zero : ∀ j : Fin N, ∀ Y : TokenSeq d (n j),
      Set.range Y = Set.range (D.outputs j) → f j Y (D.outputs j) = 0 :=
    fun j Y h ↦ (hf_iff j Y).mpr h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hinterp : θLim ∈ interpolatingParamSet D T τ := by
    rw [mem_interpolatingParamSet_iff]; intro j; rw [← hf_iff j]
    refine le_antisymm ?_ (hf_nonneg j _)
    by_contra! hgt
    let g : Token P → ℝ := fun θ ↦ f j ((T θ).evalSoftmax τ (D.inputs j)) (D.outputs j)
    have hg_lsc : LowerSemicontinuous g := (hf_lsc j).comp (hT j)
    have hev_gt : ∀ᶠ k in Filter.atTop, g θLim / 2 < g (θSeq (φ k)) :=
      hlim (hg_lsc θLim (g θLim / 2) (half_lt_self hgt))
    have hbound_zero : Filter.Tendsto (fun k ↦ (N : ℝ) * (εSeq (φ k) * κ θ₀Star))
        Filter.atTop (nhds 0) := by
      have h0 : (N : ℝ) * (0 * κ θ₀Star) = 0 := by ring
      rw [← h0]
      exact tendsto_const_nhds.mul ((hε_tendsto.comp hφ.tendsto_atTop).mul tendsto_const_nhds)
    have hev_lt : ∀ᶠ k in Filter.atTop, (N : ℝ) * (εSeq (φ k) * κ θ₀Star) < g θLim / 2 :=
      hbound_zero (Iio_mem_nhds (half_pos hgt))
    obtain ⟨k, hk_gt, hk_lt⟩ := (hev_gt.and hev_lt).exists
    have hobj := tikhonovObjective_le_mul_min hf_zero (hmin (φ k)) hθ₀Star_mem
    rw [tikhonovObjective_def] at hobj
    have hreg_nonneg : 0 ≤ εSeq (φ k) * κ (θSeq (φ k)) :=
      mul_nonneg (hε_pos (φ k)).le (hκ_nonneg _)
    have hsum_le : (1 / (N : ℝ)) * ∑ i : Fin N,
        f i ((T (θSeq (φ k))).evalSoftmax τ (D.inputs i)) (D.outputs i) ≤
          εSeq (φ k) * κ θ₀Star := by linarith
    have hterm_le : g (θSeq (φ k)) ≤
        ∑ i : Fin N, f i ((T (θSeq (φ k))).evalSoftmax τ (D.inputs i)) (D.outputs i) :=
      Finset.single_le_sum
        (f := fun i : Fin N ↦ f i ((T (θSeq (φ k))).evalSoftmax τ (D.inputs i)) (D.outputs i))
        (fun i _ ↦ hf_nonneg i _) (Finset.mem_univ j)
    have hmul_le :
        ∑ i : Fin N, f i ((T (θSeq (φ k))).evalSoftmax τ (D.inputs i)) (D.outputs i) ≤
          (N : ℝ) * (εSeq (φ k) * κ θ₀Star) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_le hN_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hN_pos.ne', one_mul] at hmul
    linarith
  refine ⟨hinterp, fun θ hθ ↦ le_trans ?_ (hθ₀Star_min hθ)⟩
  by_contra! hlt
  have hev : ∀ᶠ k in Filter.atTop, κ θ₀Star < κ (θSeq (φ k)) :=
    hlim (hκ_lsc θLim (κ θ₀Star) hlt)
  obtain ⟨k, hk⟩ := hev.exists
  have hle : κ (θSeq (φ k)) ≤ κ θ₀Star :=
    reg_le_min_of_isMinOn_tikhonovObjective (hε_pos (φ k)) hf_nonneg hf_zero
      (hmin (φ k)) hθ₀Star_mem
  linarith

/-- Combined four-part Tikhonov regularization convergence theorem for softmax transformers
matching the structure of the constrained and unconstrained training problems. -/
theorem tikhonov_regularization_convergence {d d' N P : ℕ} {n m : Fin N → ℕ} [NeZero N]
    (D : SeqDataset d N n m) (T : Token P → Transformer d d') (τ : ℝ)
    (f : ∀ j : Fin N, TokenSeq d (n j) → TokenSeq d (m j) → ℝ)
    (κ : Token P → ℝ) (θ₀ : Token P)
    (hT : ∀ j : Fin N, Continuous fun θ ↦ (T θ).evalSoftmax τ (D.inputs j))
    (hθ₀ : θ₀ ∈ interpolatingParamSet D T τ)
    (hf_nonneg : ∀ j : Fin N, ∀ Y : TokenSeq d (n j), 0 ≤ f j Y (D.outputs j))
    (hf_iff : ∀ j : Fin N, ∀ Y : TokenSeq d (n j),
      f j Y (D.outputs j) = 0 ↔ Set.range Y = Set.range (D.outputs j))
    (hf_lsc : ∀ j : Fin N, LowerSemicontinuous fun Y : TokenSeq d (n j) ↦ f j Y (D.outputs j))
    (hκ_nonneg : ∀ θ : Token P, 0 ≤ κ θ) (hκ_lsc : LowerSemicontinuous κ)
    (hκ_sub : ∀ c : ℝ, IsCompact {θ : Token P | κ θ ≤ c}) :
    (∃ θ₀Star ∈ interpolatingParamSet D T τ, IsMinOn κ (interpolatingParamSet D T τ) θ₀Star) ∧
    (∀ (ε : ℝ) (θStar θ₀Star : Token P), 0 < ε →
      IsMinOn (tikhonovObjective D T τ f κ ε) Set.univ θStar →
      θ₀Star ∈ interpolatingParamSet D T τ →
      tikhonovObjective D T τ f κ ε θStar ≤ ε * κ θ₀Star ∧ κ θStar ≤ κ θ₀Star) ∧
    (∀ (εSeq : ℕ → ℝ) (θSeq : ℕ → Token P), (∀ k, 0 < εSeq k) →
      (∀ k, IsMinOn (tikhonovObjective D T τ f κ (εSeq k)) Set.univ (θSeq k)) →
      ∃ θLim : Token P, ∃ φ : ℕ → ℕ,
        StrictMono φ ∧ Filter.Tendsto (θSeq ∘ φ) Filter.atTop (nhds θLim)) ∧
    (∀ (εSeq : ℕ → ℝ) (θSeq : ℕ → Token P) (θLim : Token P) (φ : ℕ → ℕ),
      (∀ k, 0 < εSeq k) → Filter.Tendsto εSeq Filter.atTop (nhds 0) →
      (∀ k, IsMinOn (tikhonovObjective D T τ f κ (εSeq k)) Set.univ (θSeq k)) →
      StrictMono φ → Filter.Tendsto (θSeq ∘ φ) Filter.atTop (nhds θLim) →
      θLim ∈ interpolatingParamSet D T τ ∧ IsMinOn κ (interpolatingParamSet D T τ) θLim) := by
  have hf_zero : ∀ j : Fin N, ∀ Y : TokenSeq d (n j),
      Set.range Y = Set.range (D.outputs j) → f j Y (D.outputs j) = 0 :=
    fun j Y h ↦ (hf_iff j Y).mpr h
  obtain ⟨θ₀Star, hθ₀Star_mem, hθ₀Star_min⟩ :=
    exists_isMinOn_interpolatingParamSet hT hθ₀ hκ_lsc hκ_sub
  refine ⟨⟨θ₀Star, hθ₀Star_mem, hθ₀Star_min⟩, ?_, ?_, ?_⟩
  · intro ε θStar θ₀' hε hmin hθ₀'
    exact ⟨tikhonovObjective_le_mul_min hf_zero hmin hθ₀',
      reg_le_min_of_isMinOn_tikhonovObjective hε hf_nonneg hf_zero hmin hθ₀'⟩
  · intro εSeq θSeq hε hmin
    exact exists_subseq_tendsto_of_isMinOn_tikhonovObjective
      hf_nonneg hf_zero hθ₀Star_mem hκ_sub hε hmin
  · intro εSeq θSeq θLim φ hε_pos hε_tendsto hmin hφ hlim
    exact isMinOn_interpolatingParamSet_of_tendsto_subseq
      hf_nonneg hf_iff hf_lsc hT hκ_nonneg hκ_lsc hθ₀Star_mem hθ₀Star_min
      hε_pos hε_tendsto hmin hφ hlim

/-- Coercive-only four-part Tikhonov regularization convergence theorem for softmax transformers
assuming lower semicontinuity and coercivity ($\lim_{\|\theta\| \to \infty} \kappa(\theta) =
\infty$) instead of explicit compact sublevel sets. Unconstrained minimizer existence for each
$\varepsilon > 0$ is given by `exists_isMinOn_tikhonovObjective_of_coercive`. -/
theorem tikhonov_regularization_convergence_of_coercive {d d' N P : ℕ} {n m : Fin N → ℕ}
    [NeZero N] (D : SeqDataset d N n m) (T : Token P → Transformer d d') (τ : ℝ)
    (f : ∀ j : Fin N, TokenSeq d (n j) → TokenSeq d (m j) → ℝ)
    (κ : Token P → ℝ) (θ₀ : Token P)
    (hT : ∀ j : Fin N, Continuous fun θ ↦ (T θ).evalSoftmax τ (D.inputs j))
    (hθ₀ : θ₀ ∈ interpolatingParamSet D T τ)
    (hf_nonneg : ∀ j : Fin N, ∀ Y : TokenSeq d (n j), 0 ≤ f j Y (D.outputs j))
    (hf_iff : ∀ j : Fin N, ∀ Y : TokenSeq d (n j),
      f j Y (D.outputs j) = 0 ↔ Set.range Y = Set.range (D.outputs j))
    (hf_lsc : ∀ j : Fin N, LowerSemicontinuous fun Y : TokenSeq d (n j) ↦ f j Y (D.outputs j))
    (hκ_nonneg : ∀ θ : Token P, 0 ≤ κ θ) (hκ_lsc : LowerSemicontinuous κ)
    (hκ_coercive : ∀ M : ℝ, ∃ R : ℝ, ∀ θ : Token P, R ≤ ‖θ‖ → M ≤ κ θ) :
    (∃ θ₀Star ∈ interpolatingParamSet D T τ, IsMinOn κ (interpolatingParamSet D T τ) θ₀Star) ∧
    (∀ (ε : ℝ) (θStar θ₀Star : Token P), 0 < ε →
      IsMinOn (tikhonovObjective D T τ f κ ε) Set.univ θStar →
      θ₀Star ∈ interpolatingParamSet D T τ →
      tikhonovObjective D T τ f κ ε θStar ≤ ε * κ θ₀Star ∧ κ θStar ≤ κ θ₀Star) ∧
    (∀ (εSeq : ℕ → ℝ) (θSeq : ℕ → Token P), (∀ k, 0 < εSeq k) →
      (∀ k, IsMinOn (tikhonovObjective D T τ f κ (εSeq k)) Set.univ (θSeq k)) →
      ∃ θLim : Token P, ∃ φ : ℕ → ℕ,
        StrictMono φ ∧ Filter.Tendsto (θSeq ∘ φ) Filter.atTop (nhds θLim)) ∧
    (∀ (εSeq : ℕ → ℝ) (θSeq : ℕ → Token P) (θLim : Token P) (φ : ℕ → ℕ),
      (∀ k, 0 < εSeq k) → Filter.Tendsto εSeq Filter.atTop (nhds 0) →
      (∀ k, IsMinOn (tikhonovObjective D T τ f κ (εSeq k)) Set.univ (θSeq k)) →
      StrictMono φ → Filter.Tendsto (θSeq ∘ φ) Filter.atTop (nhds θLim) →
      θLim ∈ interpolatingParamSet D T τ ∧ IsMinOn κ (interpolatingParamSet D T τ) θLim) :=
  tikhonov_regularization_convergence D T τ f κ θ₀ hT hθ₀ hf_nonneg hf_iff hf_lsc hκ_nonneg
    hκ_lsc (isCompact_sublevel_of_tendsto_cocompact hκ_lsc
      (tendsto_cocompact_iff_forall_norm_le.mpr hκ_coercive))

/-! ### Section 2 (Example 2.2): Squared Hausdorff Loss and Squared $\ell^2$ Regularizer -/

/-- Squared discrete Hausdorff loss $f(X, Y) = d_H(X, Y)^2$ between non-empty token
sequences. -/
noncomputable def sqHausdorffLoss {d n m : ℕ} [NeZero n] [NeZero m]
    (X : TokenSeq d n) (Y : TokenSeq d m) : ℝ :=
  (seqHausdorffDist X Y) ^ 2

/-- Definitional unfolding of `sqHausdorffLoss`. -/
theorem sqHausdorffLoss_def {d n m : ℕ} [NeZero n] [NeZero m]
    (X : TokenSeq d n) (Y : TokenSeq d m) :
    sqHausdorffLoss X Y = (seqHausdorffDist X Y) ^ 2 := rfl

/-- The squared Hausdorff loss is always non-negative. -/
theorem sqHausdorffLoss_nonneg {d n m : ℕ} [NeZero n] [NeZero m]
    (X : TokenSeq d n) (Y : TokenSeq d m) : 0 ≤ sqHausdorffLoss X Y :=
  sq_nonneg _

/-- The squared Hausdorff loss vanishes if and only if the two sequences have the same underlying
token set. -/
theorem sqHausdorffLoss_eq_zero_iff {d n m : ℕ} [NeZero n] [NeZero m]
    (X : TokenSeq d n) (Y : TokenSeq d m) :
    sqHausdorffLoss X Y = 0 ↔ Set.range X = Set.range Y := by
  rw [sqHausdorffLoss_def, sq_eq_zero_iff, seqHausdorffDist_eq_zero_iff]

/-- The discrete Hausdorff distance is jointly continuous in $(X, Y)$. -/
theorem continuous_seqHausdorffDist {d n m : ℕ} [NeZero n] [NeZero m] :
    Continuous fun p : TokenSeq d n × TokenSeq d m ↦ seqHausdorffDist p.1 p.2 := by
  simp_rw [seqHausdorffDist_def]
  have hnorm : ∀ (i : Fin n) (j : Fin m),
      Continuous fun p : TokenSeq d n × TokenSeq d m ↦ ‖p.1 i - p.2 j‖ := fun i j ↦
    (((continuous_apply i).comp continuous_fst).sub
      ((continuous_apply j).comp continuous_snd)).norm
  have h1 : Continuous fun p : TokenSeq d n × TokenSeq d m ↦
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Finset.univ.inf' Finset.univ_nonempty fun j ↦ ‖p.1 i - p.2 j‖ :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      Continuous.finset_inf'_apply Finset.univ_nonempty fun j _ ↦ hnorm i j
  have h2 : Continuous fun p : TokenSeq d n × TokenSeq d m ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ ‖p.1 i - p.2 j‖ :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦
      Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦ hnorm i j
  exact h1.max h2

/-- The squared Hausdorff loss is jointly continuous in $(X, Y)$. -/
theorem continuous_sqHausdorffLoss {d n m : ℕ} [NeZero n] [NeZero m] :
    Continuous fun p : TokenSeq d n × TokenSeq d m ↦ sqHausdorffLoss p.1 p.2 :=
  (continuous_pow 2).comp (continuous_seqHausdorffDist (d := d) (n := n) (m := m))

/-- For a fixed target sequence $Y$, the discrete Hausdorff distance $X \mapsto d_H(X, Y)$ is
continuous. -/
theorem continuous_seqHausdorffDist_left {d n m : ℕ} [NeZero n] [NeZero m]
    (Y : TokenSeq d m) : Continuous fun X : TokenSeq d n ↦ seqHausdorffDist X Y := by
  simp_rw [seqHausdorffDist_def]
  have hnorm : ∀ (i : Fin n) (j : Fin m),
      Continuous fun X : TokenSeq d n ↦ ‖X i - Y j‖ := fun i j ↦
    ((continuous_apply i).sub continuous_const).norm
  have h1 : Continuous fun X : TokenSeq d n ↦
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Finset.univ.inf' Finset.univ_nonempty fun j ↦ ‖X i - Y j‖ :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      Continuous.finset_inf'_apply Finset.univ_nonempty fun j _ ↦ hnorm i j
  have h2 : Continuous fun X : TokenSeq d n ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦
        Finset.univ.inf' Finset.univ_nonempty fun i ↦ ‖X i - Y j‖ :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦
      Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦ hnorm i j
  exact h1.max h2

/-- For a fixed target sequence $Y$, the squared Hausdorff loss $X \mapsto d_H(X, Y)^2$ is
continuous. -/
theorem continuous_sqHausdorffLoss_left {d n m : ℕ} [NeZero n] [NeZero m]
    (Y : TokenSeq d m) : Continuous fun X : TokenSeq d n ↦ sqHausdorffLoss X Y :=
  (continuous_pow 2).comp (continuous_seqHausdorffDist_left Y)

/-- For a fixed target sequence $Y$, the squared Hausdorff loss $X \mapsto d_H(X, Y)^2$ is
lower semicontinuous. -/
theorem lowerSemicontinuous_sqHausdorffLoss_left {d n m : ℕ} [NeZero n] [NeZero m]
    (Y : TokenSeq d m) : LowerSemicontinuous fun X : TokenSeq d n ↦ sqHausdorffLoss X Y :=
  (continuous_sqHausdorffLoss_left Y).lowerSemicontinuous

/-- For a single-point output sequence $Y \in (\mathbb{R}^d)^1$, the discrete Hausdorff distance
reduces to $\max_{i \in [n]} \|X_i - Y_0\|_2$. -/
theorem seqHausdorffDist_singleton_right {d n : ℕ} [NeZero n]
    (X : TokenSeq d n) (Y : TokenSeq d 1) :
    seqHausdorffDist X Y = Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ ‖X i - Y 0‖ := by
  rw [seqHausdorffDist_def]
  have hinf1 : ∀ i : Fin n,
      (Finset.univ.inf' Finset.univ_nonempty fun j : Fin 1 ↦ ‖X i - Y j‖) = ‖X i - Y 0‖ := by
    intro i; simp
  have hsup2 :
      (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 1 ↦
        Finset.univ.inf' Finset.univ_nonempty fun i : Fin n ↦ ‖X i - Y j‖) =
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin n ↦ ‖X i - Y 0‖ := by
    simp
  simp_rw [hinf1, hsup2]
  exact max_eq_left ((Finset.inf'_le (fun i : Fin n ↦ ‖X i - Y 0‖) (Finset.mem_univ 0)).trans
    (Finset.le_sup' (fun i : Fin n ↦ ‖X i - Y 0‖) (Finset.mem_univ 0)))

/-- For a single-point output sequence $Y \in (\mathbb{R}^d)^1$, the squared Hausdorff loss
equals $(\max_{i \in [n]} \|X_i - Y_0\|_2)^2$. -/
theorem sqHausdorffLoss_singleton_right {d n : ℕ} [NeZero n]
    (X : TokenSeq d n) (Y : TokenSeq d 1) :
    sqHausdorffLoss X Y =
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ ‖X i - Y 0‖) ^ 2 := by
  rw [sqHausdorffLoss_def, seqHausdorffDist_singleton_right]

/-- For a single-point output sequence $Y \in (\mathbb{R}^d)^1$, the squared Hausdorff loss
equals $\max_{i \in [n]} \|X_i - Y_0\|_2^2$. -/
theorem sqHausdorffLoss_singleton_right_eq_sup' {d n : ℕ} [NeZero n]
    (X : TokenSeq d n) (Y : TokenSeq d 1) :
    sqHausdorffLoss X Y =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ ‖X i - Y 0‖ ^ 2 := by
  rw [sqHausdorffLoss_singleton_right]
  apply le_antisymm
  · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin n ↦ ‖X i - Y 0‖)
    rw [hmax]
    exact Finset.le_sup' (fun i : Fin n ↦ ‖X i - Y 0‖ ^ 2) hi₀
  · rw [Finset.sup'_le_iff]
    intro i _
    exact pow_le_pow_left₀ (norm_nonneg _)
      (Finset.le_sup' (fun k : Fin n ↦ ‖X k - Y 0‖) (Finset.mem_univ i)) 2

/-- Squared $\ell^2$ parameter regularizer $\kappa(\theta) = \|\theta\|_2^2$ on `Token P`. -/
noncomputable def l2SqRegularizer {P : ℕ} (θ : Token P) : ℝ := ‖θ‖ ^ 2

/-- Definitional unfolding of `l2SqRegularizer`. -/
theorem l2SqRegularizer_def {P : ℕ} (θ : Token P) : l2SqRegularizer θ = ‖θ‖ ^ 2 := rfl

/-- The squared $\ell^2$ regularizer is always non-negative. -/
theorem l2SqRegularizer_nonneg {P : ℕ} (θ : Token P) : 0 ≤ l2SqRegularizer θ :=
  sq_nonneg _

/-- The squared $\ell^2$ regularizer is continuous on `Token P`. -/
theorem continuous_l2SqRegularizer {P : ℕ} : Continuous (@l2SqRegularizer P) :=
  continuous_norm.pow 2

/-- The squared $\ell^2$ regularizer is lower semicontinuous on `Token P`. -/
theorem lowerSemicontinuous_l2SqRegularizer {P : ℕ} : LowerSemicontinuous (@l2SqRegularizer P) :=
  continuous_l2SqRegularizer.lowerSemicontinuous

/-- The squared $\ell^2$ regularizer is coercive along the cocompact filter on `Token P`. -/
theorem tendsto_cocompact_l2SqRegularizer {P : ℕ} :
    Filter.Tendsto (@l2SqRegularizer P) (Filter.cocompact (Token P)) Filter.atTop := by
  have hsq : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max b 1, fun x hx ↦ ?_⟩
    nlinarith [le_max_left b 1, le_max_right b 1]
  exact (hsq.comp (tendsto_norm_cocompact_atTop (E := Token P))).congr fun _ ↦ rfl

/-- Every sublevel set $\{\theta \in \mathbb{R}^P : \|\theta\|_2^2 \le c\}$ of `l2SqRegularizer`
is compact. -/
theorem isCompact_sublevel_l2SqRegularizer {P : ℕ} (c : ℝ) :
    IsCompact {θ : Token P | l2SqRegularizer θ ≤ c} :=
  isCompact_sublevel_of_tendsto_cocompact lowerSemicontinuous_l2SqRegularizer
    tendsto_cocompact_l2SqRegularizer c

/-- Specialization of the four-part Tikhonov regularization convergence theorem to the squared
Hausdorff loss `sqHausdorffLoss` and squared $\ell^2$ regularizer `l2SqRegularizer`. -/
theorem tikhonov_regularization_convergence_sqHausdorff_l2 {d d' N P : ℕ} {n m : Fin N → ℕ}
    [NeZero N] [∀ j : Fin N, NeZero (n j)] [∀ j : Fin N, NeZero (m j)]
    (D : SeqDataset d N n m) (T : Token P → Transformer d d') (τ : ℝ) (θ₀ : Token P)
    (hT : ∀ j : Fin N, Continuous fun θ ↦ (T θ).evalSoftmax τ (D.inputs j))
    (hθ₀ : θ₀ ∈ interpolatingParamSet D T τ) :
    (∃ θ₀Star ∈ interpolatingParamSet D T τ,
      IsMinOn l2SqRegularizer (interpolatingParamSet D T τ) θ₀Star) ∧
    (∀ (ε : ℝ) (θStar θ₀Star : Token P), 0 < ε →
      IsMinOn (tikhonovObjective D T τ (fun _ ↦ sqHausdorffLoss) l2SqRegularizer ε)
        Set.univ θStar →
      θ₀Star ∈ interpolatingParamSet D T τ →
      tikhonovObjective D T τ (fun _ ↦ sqHausdorffLoss) l2SqRegularizer ε θStar ≤
        ε * l2SqRegularizer θ₀Star ∧ l2SqRegularizer θStar ≤ l2SqRegularizer θ₀Star) ∧
    (∀ (εSeq : ℕ → ℝ) (θSeq : ℕ → Token P), (∀ k, 0 < εSeq k) →
      (∀ k, IsMinOn (tikhonovObjective D T τ (fun _ ↦ sqHausdorffLoss) l2SqRegularizer (εSeq k))
        Set.univ (θSeq k)) →
      ∃ θLim : Token P, ∃ φ : ℕ → ℕ,
        StrictMono φ ∧ Filter.Tendsto (θSeq ∘ φ) Filter.atTop (nhds θLim)) ∧
    (∀ (εSeq : ℕ → ℝ) (θSeq : ℕ → Token P) (θLim : Token P) (φ : ℕ → ℕ),
      (∀ k, 0 < εSeq k) → Filter.Tendsto εSeq Filter.atTop (nhds 0) →
      (∀ k, IsMinOn (tikhonovObjective D T τ (fun _ ↦ sqHausdorffLoss) l2SqRegularizer (εSeq k))
        Set.univ (θSeq k)) →
      StrictMono φ → Filter.Tendsto (θSeq ∘ φ) Filter.atTop (nhds θLim) →
      θLim ∈ interpolatingParamSet D T τ ∧
        IsMinOn l2SqRegularizer (interpolatingParamSet D T τ) θLim) :=
  tikhonov_regularization_convergence D T τ (fun _ ↦ sqHausdorffLoss) l2SqRegularizer θ₀
    hT hθ₀ (fun _ Y ↦ sqHausdorffLoss_nonneg Y _)
    (fun j Y ↦ sqHausdorffLoss_eq_zero_iff Y (D.outputs j))
    (fun j ↦ lowerSemicontinuous_sqHausdorffLoss_left (D.outputs j))
    l2SqRegularizer_nonneg lowerSemicontinuous_l2SqRegularizer isCompact_sublevel_l2SqRegularizer

/-- Specialization of `tikhonov_regularization_convergence_sqHausdorff_l2` to the low-rank/scalar
parameter decoding `decodeLowRankTransformer d d' L` matching the fixed attention subspaces
$\mathcal{V} = \{\alpha I_d\}$ and $\mathcal{A} = \{\xi I_d + v v^\top\}$. -/
theorem tikhonov_regularization_convergence_lowRank_sqHausdorff_l2 {d d' L N : ℕ}
    {n m : Fin N → ℕ} [NeZero N] [∀ j : Fin N, NeZero (n j)] [∀ j : Fin N, NeZero (m j)]
    (D : SeqDataset d N n m) (τ : ℝ) (θ₀ : Token (L * lowRankBlockParamDim d d'))
    (hθ₀ : θ₀ ∈ interpolatingParamSet D (decodeLowRankTransformer d d' L) τ) :
    (∃ θ₀Star ∈ interpolatingParamSet D (decodeLowRankTransformer d d' L) τ,
      IsMinOn l2SqRegularizer (interpolatingParamSet D (decodeLowRankTransformer d d' L) τ)
        θ₀Star) ∧
    (∀ (ε : ℝ) (θStar θ₀Star : Token (L * lowRankBlockParamDim d d')), 0 < ε →
      IsMinOn (tikhonovObjective D (decodeLowRankTransformer d d' L) τ
          (fun _ ↦ sqHausdorffLoss) l2SqRegularizer ε)
        Set.univ θStar →
      θ₀Star ∈ interpolatingParamSet D (decodeLowRankTransformer d d' L) τ →
      tikhonovObjective D (decodeLowRankTransformer d d' L) τ
          (fun _ ↦ sqHausdorffLoss) l2SqRegularizer ε θStar ≤
        ε * l2SqRegularizer θ₀Star ∧ l2SqRegularizer θStar ≤ l2SqRegularizer θ₀Star) ∧
    (∀ (εSeq : ℕ → ℝ) (θSeq : ℕ → Token (L * lowRankBlockParamDim d d')), (∀ k, 0 < εSeq k) →
      (∀ k, IsMinOn (tikhonovObjective D (decodeLowRankTransformer d d' L) τ
          (fun _ ↦ sqHausdorffLoss) l2SqRegularizer (εSeq k))
        Set.univ (θSeq k)) →
      ∃ θLim : Token (L * lowRankBlockParamDim d d'), ∃ φ : ℕ → ℕ,
        StrictMono φ ∧ Filter.Tendsto (θSeq ∘ φ) Filter.atTop (nhds θLim)) ∧
    (∀ (εSeq : ℕ → ℝ) (θSeq : ℕ → Token (L * lowRankBlockParamDim d d'))
        (θLim : Token (L * lowRankBlockParamDim d d')) (φ : ℕ → ℕ),
      (∀ k, 0 < εSeq k) → Filter.Tendsto εSeq Filter.atTop (nhds 0) →
      (∀ k, IsMinOn (tikhonovObjective D (decodeLowRankTransformer d d' L) τ
          (fun _ ↦ sqHausdorffLoss) l2SqRegularizer (εSeq k))
        Set.univ (θSeq k)) →
      StrictMono φ → Filter.Tendsto (θSeq ∘ φ) Filter.atTop (nhds θLim) →
      θLim ∈ interpolatingParamSet D (decodeLowRankTransformer d d' L) τ ∧
        IsMinOn l2SqRegularizer (interpolatingParamSet D (decodeLowRankTransformer d d' L) τ)
          θLim) :=
  tikhonov_regularization_convergence_sqHausdorff_l2 D (decodeLowRankTransformer d d' L) τ θ₀
    (fun j ↦ continuous_evalSoftmax_decodeLowRankTransformer τ (D.inputs j)) hθ₀

end Papers.arxiv_2502_02270

end
