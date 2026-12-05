module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Petreczky, Ziad Alkhoury, Guillaume
   Mercère, "On the equivalence between functionally affine LPV state-space representations and
   LFT models", arXiv:2505.14993, https://arxiv.org/abs/2505.14993. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14993.Defs

/-!
# Factored Minimal Realizations for the Auxiliary Basis Series

Direct factored constructions from Remark `rem:comp1` (`rem:comp1:lem0`, `rem:comp1:lem`,
`rem:comp1:lem1`) establishing reachability of `tildeM_Psi`, full-rank minimality in the
single-basis case (`Unique Ψ`), and the minimal factored realization `factoredPsiLFT M L R`
for full-column-rank `L` and full-row-rank `R`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_14993

open RobustControl Dynamics
open scoped Matrix Kronecker

section AuxiliaryMinimalAndFactored

/-- Factored minimal-dimension realization `(F ⊗ I_W, G ⊗ R, H ⊗ L, 0)` from `rem:comp1:lem1`
for a singleton basis `[Unique Ψ]` when `[[A₁, B₁], [C₁, D₁]] = L * R`. -/
def factoredPsiLFT {ι : Type*} {S : ι → Type*} {Ψ X U Y W : Type*}
    [Unique Ψ] [DecidableEq W] (M : DiscreteLFT ι S (Fin 1) Ψ ℝ)
    (L : Matrix (X ⊕ Y) W ℝ) (R : Matrix W (X ⊕ U) ℝ) :
    DiscreteLFT ι (fun i ↦ S i × W) (X ⊕ U) (X ⊕ Y) ℝ where
  A := (M.kronRight W).A
  B := Matrix.of fun p col ↦ M.B ⟨p.1, p.2.1⟩ 0 * R p.2.2 col
  C := Matrix.of fun row q ↦ M.C default ⟨q.1, q.2.1⟩ * L row q.2.2
  D := 0

section FactoredPsiLFTLemmas
variable {ι : Type*} {S : ι → Type*} {Ψ X U Y W : Type*} [Unique Ψ] [DecidableEq W]
  (M : DiscreteLFT ι S (Fin 1) Ψ ℝ) (L : Matrix (X ⊕ Y) W ℝ) (R : Matrix W (X ⊕ U) ℝ)
theorem factoredPsiLFT_def : factoredPsiLFT M L R =
    { A := (M.kronRight W).A
      B := Matrix.of fun p col ↦ M.B ⟨p.1, p.2.1⟩ 0 * R p.2.2 col
      C := Matrix.of fun row q ↦ M.C default ⟨q.1, q.2.1⟩ * L row q.2.2
      D := 0 } := by rfl
@[simp] lemma factoredPsiLFT_A : (factoredPsiLFT M L R).A = (M.kronRight W).A := by rfl
@[simp] lemma factoredPsiLFT_B :
    (factoredPsiLFT M L R).B = Matrix.of fun p col ↦ M.B ⟨p.1, p.2.1⟩ 0 * R p.2.2 col := by rfl
@[simp] lemma factoredPsiLFT_C :
    (factoredPsiLFT M L R).C =
      Matrix.of fun row q ↦ M.C default ⟨q.1, q.2.1⟩ * L row q.2.2 := by rfl
@[simp] lemma factoredPsiLFT_D : (factoredPsiLFT M L R).D = 0 := by rfl
end FactoredPsiLFTLemmas

private lemma vecMul_eq_zero_of_surjective_mulVec {m n : Type*} [Fintype m] [Fintype n]
    {R : Matrix m n ℝ} (hR : Function.Surjective R.mulVec) {v : m → ℝ}
    (hv : v ᵥ* R = 0) : v = 0 := by
  obtain ⟨x, hx⟩ := hR v
  have hdot : v ⬝ᵥ v = 0 := by nth_rw 2 [← hx]; rw [Matrix.dotProduct_mulVec, hv, zero_dotProduct]
  ext i; exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_self_nonneg (v j)).mp hdot i (Finset.mem_univ i))

private lemma kronRight_reachWord_apply {ι Ψ U' Y' W : Type*} {S : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [Fintype W] [DecidableEq W]
    (M : DiscreteLFT ι S (Fin 1) Ψ ℝ) (M' : DiscreteLFT ι (fun i ↦ S i × W) U' Y' ℝ)
    (R : Matrix W U' ℝ) (hA : M'.A = (M.kronRight W).A)
    (hB : ∀ j a w' col, M'.B ⟨j, (a, w')⟩ col = M.B ⟨j, a⟩ 0 * R w' col)
    (w : List ι) (j : ι) (a : S j) (w' : W) (col : U') :
    M'.reachWord w j (a, w') col = M.reachWord w j a 0 * R w' col := by
  induction w using List.reverseRecOn generalizing j a w' with
  | nil => simp [DiscreteLFT.blockB_apply, hB]
  | append_singleton w k ih =>
    rw [DiscreteLFT.reachWord_append_singleton, DiscreteLFT.reachWord_append_singleton,
      Matrix.mul_apply, Fintype.sum_prod_type]
    have hblk : M'.blockA j k = (M.kronRight W).blockA j k := by
      ext p q; rw [DiscreteLFT.blockA_apply, DiscreteLFT.blockA_apply, hA]
    rw [hblk, DiscreteLFT.kronRight_blockA]
    simp_rw [Matrix.kronecker_apply, Matrix.one_apply, ih]
    have hsum : ∀ b : S k, ∑ w'' : W,
        M.blockA j k a b * (if w' = w'' then 1 else 0) * (M.reachWord w k b 0 * R w'' col) =
        M.blockA j k a b * M.reachWord w k b 0 * R w' col := fun b ↦ by
      rw [Finset.sum_eq_single w' (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp [mul_assoc]
    simp_rw [hsum, ← Finset.sum_mul, Matrix.mul_apply]

private lemma kronRight_isReachable_of_isReachable {ι Ψ U' Y' W : Type*} {S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Fintype W] [DecidableEq W] [Fintype U'] {M : DiscreteLFT ι S (Fin 1) Ψ ℝ}
    (hRm : M.IsReachable) {M' : DiscreteLFT ι (fun i ↦ S i × W) U' Y' ℝ} {R : Matrix W U' ℝ}
    (hR : Function.Surjective R.mulVec) (hA : M'.A = (M.kronRight W).A)
    (hB : ∀ j a w' col, M'.B ⟨j, (a, w')⟩ col = M.B ⟨j, a⟩ 0 * R w' col) : M'.IsReachable := by
  rw [DiscreteLFT.isReachable_iff_forall_vecMul_eq_zero] at hRm ⊢; intro j v hv
  have hrow : ∀ (w : List ι) (w' : W), ∑ b : S j, v (b, w') * M.reachWord w j b 0 = 0 := by
    intro w; let r_w : W → ℝ := fun w' ↦ ∑ b : S j, v (b, w') * M.reachWord w j b 0
    have hr0 : r_w ᵥ* R = 0 := by
      ext col; have h0 := congrFun (hv w) col
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type,
        kronRight_reachWord_apply M M' R hA hB, Pi.zero_apply] at h0 ⊢
      rw [Finset.sum_comm] at h0; simpa [r_w, Finset.sum_mul, mul_assoc] using h0
    exact congrFun (vecMul_eq_zero_of_surjective_mulVec hR hr0)
  ext ⟨a, w'⟩
  exact congrFun (hRm j (fun b ↦ v (b, w')) fun w ↦ by ext z; fin_cases z; exact hrow w w') a

/-- Reachability preservation (`rem:comp1:lem0`): if `M` is reachable, then `tildeM_Psi M sys` is
reachable. -/
theorem tildeM_Psi_isReachable_of_isReachable {ι P Ψ X U Y : Type*} {S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Fintype Ψ] [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hR : M.IsReachable)
    (sys : AffineLPV P Ψ X U Y ℝ) : (tildeM_Psi M sys).IsReachable :=
  kronRight_isReachable_of_isReachable hR (R := 1) (fun v ↦ ⟨v, Matrix.one_mulVec v⟩)
    (tildeM_Psi_A M sys) fun j a w' col ↦ by simp [DiscreteLFT.kronRight_B]

private lemma tildeM_Psi_eq_factoredPsiLFT {ι P Ψ X U Y : Type*} {S : ι → Type*}
    [Fintype Ψ] [Unique Ψ] [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
    (M : DiscreteLFT ι S (Fin 1) Ψ ℝ) (sys : AffineLPV P Ψ X U Y ℝ) :
    tildeM_Psi M sys = factoredPsiLFT M (sysBlockMatrix sys (some default)) 1 := by
  rw [tildeM_Psi_def, factoredPsiLFT_def]; congr 1
  · ext ⟨i, a, u⟩ col; simp [DiscreteLFT.kronRight_B, Matrix.one_apply]
  · ext row ⟨i, a, u⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.of_apply,
      DiscreteLFT.kronRight_C, Matrix.kronecker_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single u (fun _ _ h ↦ by simp [h]) (by simp)]; simp [mul_comm]

/-- `factoredPsiLFT` preserves strict quadratic stability of `M`. -/
theorem factoredPsiLFT_isStable {ι : Type*} {S : ι → Type*} {Ψ X U Y W : Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [Fintype W] [DecidableEq W] [Unique Ψ]
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hS : M.IsStable)
    (L : Matrix (X ⊕ Y) W ℝ) (R : Matrix W (X ⊕ U) ℝ) : (factoredPsiLFT M L R).IsStable := by
  have hK := hS.kronRight W; rw [DiscreteLFT.isStable_iff] at hK ⊢
  simpa [factoredPsiLFT_A] using hK

private lemma factoredPsiLFT_obsWord_apply {ι : Type*} {S : ι → Type*} {Ψ X U Y W : Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [Unique Ψ]
    [Fintype W] [DecidableEq W] (M : DiscreteLFT ι S (Fin 1) Ψ ℝ) (L : Matrix (X ⊕ Y) W ℝ)
    (R : Matrix W (X ⊕ U) ℝ) (i : ι) (w : List ι) (row : X ⊕ Y) (a : S i) (w' : W) :
    (factoredPsiLFT M L R).obsWord i w row (a, w') = M.obsWord i w default a * L row w' := by
  induction w generalizing i a w' with
  | nil => simp [DiscreteLFT.blockC_apply]
  | cons k w ih =>
    rw [DiscreteLFT.obsWord_cons, DiscreteLFT.obsWord_cons, Matrix.mul_apply,
      Fintype.sum_prod_type]
    have hA : (factoredPsiLFT M L R).blockA k i = (M.kronRight W).blockA k i := by
      ext p q; rw [DiscreteLFT.blockA_apply, DiscreteLFT.blockA_apply, factoredPsiLFT_A]
    rw [hA, DiscreteLFT.kronRight_blockA]; simp_rw [Matrix.kronecker_apply, Matrix.one_apply, ih]
    have hsum : ∀ b : S k, ∑ w'' : W,
        M.obsWord k w default b * L row w'' * (M.blockA k i b a * (if w'' = w' then 1 else 0)) =
        M.obsWord k w default b * M.blockA k i b a * L row w' := fun b ↦ by
      rw [Finset.sum_eq_single w' (fun _ _ h ↦ by simp [h]) (by simp)]
      simp [mul_assoc, mul_comm (L row w')]
    simp_rw [hsum, ← Finset.sum_mul, Matrix.mul_apply]

/-- `factoredPsiLFT M L R` realizes `tildeS_Sigma M sys` whenever `M.D = 0` and
`L * R = sysBlockMatrix sys (some default)` (`rem:comp1:lem1`). -/
theorem factoredPsiLFT_formalIO {ι : Type*} {S : ι → Type*} {P Ψ X U Y W : Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [Fintype Ψ]
    [Unique Ψ] [Fintype W] [DecidableEq W] {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hD : M.D = 0)
    (sys : AffineLPV P Ψ X U Y ℝ) (L : Matrix (X ⊕ Y) W ℝ) (R : Matrix W (X ⊕ U) ℝ)
    (hLR : L * R = sysBlockMatrix sys (some default)) :
    (factoredPsiLFT M L R).formalIO = tildeS_Sigma M sys := by
  funext ν; cases ν with
  | nil => rw [DiscreteLFT.formalIO_nil, factoredPsiLFT_D, tildeS_Sigma_nil hD]
  | cons i rest =>
    rw [DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB]; ext row col
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [factoredPsiLFT_obsWord_apply, DiscreteLFT.blockB_apply, factoredPsiLFT_B,
      Matrix.of_apply]
    have hsum : ∑ a : S i, ∑ w' : W,
        M.obsWord i rest default a * L row w' * (M.B ⟨i, a⟩ 0 * R w' col) =
        (∑ a : S i, M.obsWord i rest default a * M.blockB i a 0) *
          (∑ w' : W, L row w' * R w' col) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
      simp [DiscreteLFT.blockB_apply]; ring
    rw [hsum, ← Matrix.mul_apply, ← DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB,
      ← Matrix.mul_apply, hLR, tildeS_Sigma_def, Fintype.sum_unique, Matrix.smul_apply,
      smul_eq_mul]

/-- `factoredPsiLFT M L R` is minimal when `M` is minimal, `L` has full column rank
(`Function.Injective L.mulVec`), and `R` has full row rank (`Function.Surjective R.mulVec`)
(`rem:comp1:lem1`). -/
theorem factoredPsiLFT_isMinimal {ι : Type*} {S : ι → Type*} {Ψ X U Y W : Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Unique Ψ] [Fintype X] [Fintype U] [Fintype W] [DecidableEq W]
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hmin : M.IsMinimal)
    {L : Matrix (X ⊕ Y) W ℝ} {R : Matrix W (X ⊕ U) ℝ}
    (hL : Function.Injective L.mulVec) (hR : Function.Surjective R.mulVec) :
    (factoredPsiLFT M L R).IsMinimal := by
  have ⟨hRm, hOm⟩ := (M.isMinimal_iff_isReachable_and_isObservable).mp hmin
  rw [DiscreteLFT.isMinimal_iff_isReachable_and_isObservable]
  refine ⟨kronRight_isReachable_of_isReachable hRm hR rfl fun _ _ _ _ ↦ rfl,
    (DiscreteLFT.isObservable_iff_forall_mulVec_eq_zero _).mpr fun i x hx ↦ ?_⟩
  have hrow : ∀ (w : List ι) (w' : W), ∑ b : S i, M.obsWord i w default b * x (b, w') = 0 := by
    intro w; let y_w : W → ℝ := fun w' ↦ ∑ b : S i, M.obsWord i w default b * x (b, w')
    have hy0 : L *ᵥ y_w = 0 := by
      ext row; have h0 := congrFun (hx w) row
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, factoredPsiLFT_obsWord_apply,
        Pi.zero_apply] at h0 ⊢
      rw [Finset.sum_comm] at h0; simp only [y_w, Finset.mul_sum]
      simp_rw [← mul_assoc, mul_comm (L row _)]; exact h0
    exact congrFun (hL (hy0.trans (Matrix.mulVec_zero _).symm))
  ext ⟨a, w'⟩
  exact congrFun ((M.isObservable_iff_forall_mulVec_eq_zero).mp hOm i (fun b ↦ x (b, w'))
    fun w ↦ by ext l; rw [Unique.eq_default l]; exact hrow w w') a

/-- Minimality of `tildeM_Psi M sys` when `Ψ` is a singleton and
`sysBlockMatrix sys (some default)` has full column rank (`rem:comp1:lem`). -/
theorem tildeM_Psi_isMinimal_of_unique {ι P Ψ X U Y : Type*} {S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Fintype Ψ] [Unique Ψ] [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hmin : M.IsMinimal) (sys : AffineLPV P Ψ X U Y ℝ)
    (hinj : Function.Injective (sysBlockMatrix sys (some default)).mulVec) :
    (tildeM_Psi M sys).IsMinimal := by
  rw [tildeM_Psi_eq_factoredPsiLFT]
  exact factoredPsiLFT_isMinimal hmin hinj (fun v ↦ ⟨v, Matrix.one_mulVec v⟩)

/-- Special case of `rem:comp1:lem1`: when `N_ψ = 1`, `B₁ = 0`, `C₁ = 0`, `D₁ = 0`, and `A₁` is
injective, `factoredPsiLFT M L R` with `L = [A₁; 0]` and `R = [I, 0]` is minimal, stable,
zero-feedthrough, and realizes `tildeS_Sigma M sys`. -/
theorem factoredPsiLFT_special_zero_BCD {ι : Type*} {S : ι → Type*} {P Ψ X U Y : Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Fintype Ψ] [Unique Ψ] [Fintype X] [DecidableEq X] [Finite U]
    {M : DiscreteLFT ι S (Fin 1) Ψ ℝ} (hmin : M.IsMinimal) (hS : M.IsStable) (hD : M.D = 0)
    (sys : AffineLPV P Ψ X U Y ℝ) (hB : sys.B (some default) = 0)
    (hC : sys.C (some default) = 0) (hD_sys : sys.D (some default) = 0)
    (hinj : Function.Injective (sys.A (some default)).mulVec) :
    let L : Matrix (X ⊕ Y) X ℝ := Matrix.of fun i j ↦ match i with
      | Sum.inl x => sys.A (some default) x j | Sum.inr _ => 0
    let R : Matrix X (X ⊕ U) ℝ := Matrix.of fun x j ↦ match j with
      | Sum.inl x' => (1 : Matrix X X ℝ) x x' | Sum.inr _ => 0
    (factoredPsiLFT M L R).IsMinimal ∧ (factoredPsiLFT M L R).IsStable ∧
      (factoredPsiLFT M L R).D = 0 ∧ (factoredPsiLFT M L R).formalIO = tildeS_Sigma M sys := by
  have _ := Fintype.ofFinite U; intro L R
  have hLR : L * R = sysBlockMatrix sys (some default) := by
    ext i j; cases i <;> cases j <;>
      simp [L, R, Matrix.mul_apply, Matrix.one_apply, hB, hC, hD_sys]
  have hL : Function.Injective L.mulVec := fun x₁ x₂ hx ↦ hinj <| by
    ext a; simpa [L, Matrix.mulVec, dotProduct] using congrFun hx (Sum.inl a)
  have hR : Function.Surjective R.mulVec := fun z ↦ ⟨Sum.elim z 0, by
    ext x; simp [R, Matrix.mulVec, dotProduct, Matrix.one_apply]⟩
  exact ⟨factoredPsiLFT_isMinimal hmin hL hR, factoredPsiLFT_isStable hS L R,
    factoredPsiLFT_D M L R, factoredPsiLFT_formalIO hD sys L R hLR⟩
end AuxiliaryMinimalAndFactored

end Papers.arxiv_2505_14993
