module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengming Xu, Mengmeng LI, "Multilevel
   constructions of constant dimension codes based on one-factorization of complete graphs",
   arXiv:2510.27071 (v1), https://arxiv.org/abs/2510.27071v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Papers.arxiv_2510_27071.FerrersRankMetric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Constructions of Optimal Ferrers Diagram Rank-Metric Codes

This module formalizes the existence of linear maximum rank-distance (MRD) codes and the five
constructions of optimal Ferrers diagram rank-metric codes (FDRMCs) in Section 2.1 of Xu and Li
(`arXiv:2510.27071v1`):
`RectFerrersDiagram.nuMin_eq_nuAt_zero`, `nuMin_eq_nuAt_zero`,
`isOptimalFDRMC_of_isFDRMC_nuAt_zero`, `IsFDRMC.exists_of_le`, `exists_isLinearMRDCode`,
`exists_isOptimalFDRMC_of_colHeight_ge` (Lemma 2.5), `exists_isOptimalFDRMC_of_missing_dots_le`
(Lemma 2.6), `exists_isOptimalFDRMC_of_dvd_chain` (Lemma 2.7), `blockMultiplesDiagram` and
`exists_isOptimalFDRMC_block_multiples` (Lemma 2.8), and `combineDiagram` (`blockFerrersDiagram`)
and `exists_isFDRMC_combineDiagram` (`exists_isFDRMC_blockFerrersDiagram`, Lemma 2.9).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2510_27071

/-! ### 1. Criteria for $v_{\min}(\mathcal{F}, \delta) = \nu_0$ and Subcode Reduction -/

private lemma card_filter_Ico {n a b : ℕ} (hb : b ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < b)).card = b - a := by
  refine (Finset.card_bij (fun j _ ↦ j.val - a) ?_ ?_ ?_).trans (Finset.card_range (b - a))
  · intro j hj; rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ h
    have := (Finset.mem_filter.mp hj₁).2.1; have := (Finset.mem_filter.mp hj₂).2.1
    exact Fin.ext (by omega)
  · intro r hr; have := Finset.mem_range.mp hr
    exact ⟨⟨a + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega,
      by dsimp; omega⟩, by dsimp; omega⟩

namespace RectFerrersDiagram

/-- If $\nu_0(\mathcal{F}, \delta) \le \nu_i(\mathcal{F}, \delta)$ for all $0 \le i < \delta$
(with $\delta \ge 1$), then $v_{\min}(\mathcal{F}, \delta) = \nu_0(\mathcal{F}, \delta)$. -/
theorem nuMin_eq_nuAt_zero_of_forall_le {m n δ : ℕ} (D : RectFerrersDiagram m n) (hδ : 1 ≤ δ)
    (h : ∀ i < δ, D.nuAt δ 0 ≤ D.nuAt δ i) : D.nuMin δ = D.nuAt δ 0 :=
  le_antisymm (D.nuMin_le_nuAt hδ) ((D.le_nuMin_iff hδ).mpr h)

/-- When $1 \le \delta \le n$ and each of the rightmost $\delta - 1$ columns of $\mathcal{F}$ has at
least $n$ dots, $v_{\min}(\mathcal{F}, \delta) = \nu_0(\mathcal{F}, \delta) =
\sum_{j < n - (\delta - 1)} \gamma_j$. -/
theorem nuMin_eq_nuAt_zero {m n δ : ℕ} (D : RectFerrersDiagram m n) (hδ : 1 ≤ δ) (hδn : δ ≤ n)
    (hcol : ∀ j : Fin n, n - (δ - 1) ≤ j.val → n ≤ D.colHeight j) :
    D.nuMin δ = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - (δ - 1)), D.colHeight j := by
  rw [← D.nuAt_zero δ]; refine D.nuMin_eq_nuAt_zero_of_forall_le hδ fun i hi ↦ ?_
  rw [D.nuAt_zero, D.nuAt_def]; set l := n - (δ - 1)
  rw [show n - (δ - 1 - i) = l + i by omega]
  let S₁ := Finset.univ.filter (fun j : Fin n ↦ j.val < l)
  let S₂ := Finset.univ.filter (fun j : Fin n ↦ l ≤ j.val ∧ j.val < l + i)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
    have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2.1; omega
  have hunion : Finset.univ.filter (fun j : Fin n ↦ j.val < l + i) = S₁ ∪ S₂ := by
    ext j; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union hdisj]
  have hcard₁ : S₁.card = l := by
    simpa [S₁] using card_filter_Ico (n := n) (a := 0) (b := l) (by omega)
  have hcard₂ : S₂.card = i := by
    simpa [S₂] using card_filter_Ico (a := l) (b := l + i) (by omega)
  have hleft : ∑ j ∈ S₁, D.colHeight j ≤ ∑ j ∈ S₁, (D.colHeight j - i) + l * i := by
    calc ∑ j ∈ S₁, D.colHeight j ≤ ∑ j ∈ S₁, ((D.colHeight j - i) + i) :=
          Finset.sum_le_sum fun j _ ↦ by omega
      _ = ∑ j ∈ S₁, (D.colHeight j - i) + l * i := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hcard₁, smul_eq_mul]
  have hright : l * i ≤ ∑ j ∈ S₂, (D.colHeight j - i) := by
    calc l * i = ∑ _j ∈ S₂, l := by rw [Finset.sum_const, hcard₂, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ S₂, (D.colHeight j - i) := Finset.sum_le_sum fun j hj ↦ by
          have := hcol j (Finset.mem_filter.mp hj).2.1; omega
  exact le_trans hleft (Nat.add_le_add_left hright _)

end RectFerrersDiagram

/-- Top-level alias for `RectFerrersDiagram.nuMin_eq_nuAt_zero`. -/
theorem nuMin_eq_nuAt_zero {m n δ : ℕ} (D : RectFerrersDiagram m n) (hδ : 1 ≤ δ) (hδn : δ ≤ n)
    (hcol : ∀ j : Fin n, n - (δ - 1) ≤ j.val → n ≤ D.colHeight j) :
    D.nuMin δ = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - (δ - 1)), D.colHeight j :=
  D.nuMin_eq_nuAt_zero hδ hδn hcol

/-- Any $[\mathcal{F}, \nu_0(\mathcal{F}, \delta), \delta]_q$ FDRMC (with $\delta \ge 1$) forces
$v_{\min}(\mathcal{F}, \delta) = \nu_0(\mathcal{F}, \delta)$ and is therefore optimal. -/
theorem isOptimalFDRMC_of_isFDRMC_nuAt_zero {F : Type*} [Field F] {m n δ : ℕ}
    {D : RectFerrersDiagram m n} {C : Submodule F (Matrix (Fin m) (Fin n) F)}
    (hδ : 1 ≤ δ) (hC : IsFDRMC F D (D.nuAt δ 0) δ C) :
    D.nuMin δ = D.nuAt δ 0 ∧ IsOptimalFDRMC F D δ C := by
  have hmin_eq : D.nuMin δ = D.nuAt δ 0 := le_antisymm (D.nuMin_le_nuAt hδ) (hC.le_nuMin hδ)
  exact ⟨hmin_eq, by rwa [isOptimalFDRMC_iff, hmin_eq]⟩

private lemma injective_of_map_eq_zero {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (h : ∀ v : V, f v = 0 → v = 0) :
    Function.Injective f :=
  LinearMap.ker_eq_bot.mp (by rw [Submodule.eq_bot_iff]; exact h)

private lemma finrank_le_inf_ker_add {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (S : Submodule F V) (f : V →ₗ[F] W) (T : Submodule F W) (hST : ∀ x ∈ S, f x ∈ T) :
    Module.finrank F S ≤ Module.finrank F ↥(S ⊓ LinearMap.ker f) + Module.finrank F T := by
  let φ : S →ₗ[F] T :=
    { toFun := fun x ↦ ⟨f x.1, hST x.1 x.2⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  let ι : LinearMap.ker φ →ₗ[F] ↥(S ⊓ LinearMap.ker f) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, congrArg Subtype.val (LinearMap.mem_ker.mp x.2)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hι : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : ↥(S ⊓ LinearMap.ker f) ↦ z.1) h))
  have h1 := LinearMap.finrank_le_finrank_of_injective hι
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 := Submodule.finrank_le (LinearMap.range φ); omega

private lemma finrank_le_sum_ker {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] :
    ∀ {p : ℕ} (K₀ : Submodule F V) (f : Fin p → (V →ₗ[F] W)) (T : Fin p → Submodule F W),
      (∀ x ∈ K₀, (∀ s : Fin p, f s x = 0) → x = 0) →
      (∀ (r : Fin p) (x : V), x ∈ K₀ → (∀ s : Fin p, s < r → f s x = 0) → f r x ∈ T r) →
      Module.finrank F K₀ ≤ ∑ r : Fin p, Module.finrank F (T r)
  | 0, K₀, _, _, hbot, _ => by
    have hK : K₀ = ⊥ := by rw [Submodule.eq_bot_iff]; exact fun x hx ↦ hbot x hx fun s ↦ s.elim0
    rw [hK, finrank_bot]; exact Nat.zero_le _
  | p + 1, K₀, f, T, hbot, hmem => by
    have h0 := finrank_le_inf_ker_add K₀ (f 0) (T 0) fun x hx ↦
      hmem 0 x hx fun s hs ↦ (Nat.not_lt_zero s.val hs).elim
    have hih := finrank_le_sum_ker (K₀ ⊓ LinearMap.ker (f 0))
      (fun s ↦ f s.succ) (fun s ↦ T s.succ)
      (fun x ⟨hx, hx0⟩ hsucc ↦ hbot x hx (Fin.cases (LinearMap.mem_ker.mp hx0) hsucc))
      (fun r x ⟨hx, hx0⟩ hlt ↦ hmem r.succ x hx (Fin.cases
        (fun _ ↦ LinearMap.mem_ker.mp hx0)
        (fun s hs ↦ hlt s (Fin.succ_lt_succ_iff.mp hs))))
    rw [Fin.sum_univ_succ]; omega

private lemma mkOptimalFDRMC {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {m n δ : ℕ}
    (D : RectFerrersDiagram m n) (hδ : 1 ≤ δ) (Φ : V →ₗ[F] Matrix (Fin m) (Fin n) F)
    (hmem : ∀ v : V, Φ v ∈ D.matrixSpace F) (hrank : ∀ v : V, v ≠ 0 → δ ≤ (Φ v).rank)
    (hdim : Module.finrank F V =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - (δ - 1)), D.colHeight j) :
    ∃ C : Submodule F (Matrix (Fin m) (Fin n) F), IsOptimalFDRMC F D δ C ∧
      IsFDRMC F D
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - (δ - 1)), D.colHeight j) δ C := by
  have hinj : Function.Injective Φ := injective_of_map_eq_zero Φ fun v hv ↦ by
    by_contra hne; have hr := hrank v hne; rw [hv, Matrix.rank_zero] at hr; omega
  have hC_fdr : IsFDRMC F D (D.nuAt δ 0) δ (LinearMap.range Φ) := by
    rw [isFDRMC_iff, D.nuAt_zero]
    exact ⟨by rintro _ ⟨v, rfl⟩; exact hmem v, (LinearMap.finrank_range_of_inj hinj).trans hdim,
      by rintro _ ⟨v, rfl⟩ hne; exact hrank v (fun h0 ↦ hne (by simp [h0]))⟩
  have hopt := (isOptimalFDRMC_of_isFDRMC_nuAt_zero hδ hC_fdr).2
  rw [D.nuAt_zero] at hC_fdr; exact ⟨LinearMap.range Φ, hopt, hC_fdr⟩

/-! ### 2. Finite Field Extensions, Twisted Skew Polynomials, and Rank Bounds -/

private theorem exists_fieldExt (F : Type*) [Field F] [Finite F] {m : ℕ} (hm : 1 ≤ m) :
    let _ : Fintype F := Fintype.ofFinite F
    ∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : Algebra F L) (_ : FiniteDimensional F L),
      Module.finrank F L = m ∧ ∃ σ : L ≃ₐ[F] L, (∀ x : L, σ x = x ^ Fintype.card F) ∧
        (∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L)) := by
  classical
  let _ := Fintype.ofFinite F; obtain ⟨p, hp⟩ := CharP.exists F; have _ : CharP F p := hp
  obtain ⟨_, hp_prime, _⟩ := FiniteField.card F p; have _ : Fact p.Prime := ⟨hp_prime⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hd_pos : 0 < Module.finrank (ZMod p) F := Module.finrank_pos
  let N := Module.finrank (ZMod p) F * m
  have hN_ne : N ≠ 0 := Nat.mul_ne_zero hd_pos.ne' (by omega)
  let L := GaloisField p N; let _ : Fintype L := Fintype.ofFinite L
  have hL_deg : Module.finrank (ZMod p) L = N := GaloisField.finrank p hN_ne
  have hdvd : Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) L := by
    rw [hL_deg]; exact dvd_mul_right _ m
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  let _ : Algebra F L := φ.toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod p) F L := IsScalarTower.of_algebraMap_eq fun x ↦
    congr_fun (congrArg DFunLike.coe (Subsingleton.elim (algebraMap (ZMod p) L)
      ((algebraMap F L).comp (algebraMap (ZMod p) F)))) x
  have hdeg : Module.finrank F L = m :=
    Nat.eq_of_mul_eq_mul_left hd_pos ((Module.finrank_mul_finrank (ZMod p) F L).trans hL_deg)
  have _ : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hdeg,
    FiniteField.frobeniusAlgEquivOfAlgebraic F L,
    fun x ↦ congr_fun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic F L) x, fun x ↦ ?_⟩
  rw [congr_fun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic F L) x]
  exact TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap x

/-- Matrix expansion of $w : \text{Fin } n \to L$ with respect to $b : \text{Basis } (\text{Fin } m)
F L$, padded with $m' - m$ bottom zero rows. -/
noncomputable def basisColsToMatrix {F L : Type*} [Field F] [AddCommGroup L] [Module F L] {m : ℕ}
    (b : Module.Basis (Fin m) F L) (m' n : ℕ) : (Fin n → L) →ₗ[F] Matrix (Fin m') (Fin n) F where
  toFun w i j := if hi : i.val < m then b.equivFun (w j) ⟨i.val, hi⟩ else 0
  map_add' w₁ w₂ := by
    ext i j; change (if hi : i.val < m then b.equivFun (w₁ j + w₂ j) ⟨i.val, hi⟩ else 0) =
      (if hi : i.val < m then b.equivFun (w₁ j) ⟨i.val, hi⟩ else 0) +
      (if hi : i.val < m then b.equivFun (w₂ j) ⟨i.val, hi⟩ else 0)
    by_cases hi : i.val < m <;> simp [hi]
  map_smul' c w := by
    ext i j; change (if hi : i.val < m then b.equivFun (c • w j) ⟨i.val, hi⟩ else 0) =
      c • (if hi : i.val < m then b.equivFun (w j) ⟨i.val, hi⟩ else 0)
    by_cases hi : i.val < m <;> simp [hi]

@[simp] lemma basisColsToMatrix_apply {F L : Type*} [Field F] [AddCommGroup L] [Module F L] {m : ℕ}
    (b : Module.Basis (Fin m) F L) (m' n : ℕ) (w : Fin n → L) (i : Fin m') (j : Fin n) :
    basisColsToMatrix b m' n w i j =
      if hi : i.val < m then b.equivFun (w j) ⟨i.val, hi⟩ else 0 := rfl

lemma mem_ker_basisColsToMatrix_mulVecLin_iff {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    {m m' n : ℕ} (b : Module.Basis (Fin m) F L) (hmm' : m ≤ m') (w : Fin n → L) (v : Fin n → F) :
    v ∈ LinearMap.ker (basisColsToMatrix b m' n w).mulVecLin ↔ ∑ j : Fin n, v j • w j = 0 := by
  rw [LinearMap.mem_ker]; constructor
  · intro hv; apply b.equivFun.injective; ext i
    have hval := congr_fun hv ⟨i.val, lt_of_lt_of_le i.isLt hmm'⟩
    change ∑ j : Fin n, basisColsToMatrix b m' n w ⟨i.val, _⟩ j * v j = 0 at hval
    simp only [basisColsToMatrix_apply, i.isLt, ↓reduceDIte] at hval
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simpa [mul_comm] using hval
  · intro hsum; ext i; change ∑ j : Fin n, basisColsToMatrix b m' n w i j * v j = 0
    by_cases hi : i.val < m
    · have hrepr := congr_fun (congrArg b.equivFun hsum) ⟨i.val, hi⟩
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrepr
      simpa [basisColsToMatrix_apply, hi, mul_comm] using hrepr
    · simp [basisColsToMatrix_apply, hi]

private lemma end_pow_succ' {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    (T : Module.End F L) (m : ℕ) (x : L) : (T ^ (m + 1)) x = T ((T ^ m) x) := by rw [pow_succ']; rfl

private lemma end_pow_succ {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    (T : Module.End F L) (m : ℕ) (x : L) : (T ^ (m + 1)) x = (T ^ m) (T x) := by rw [pow_succ]; rfl

private noncomputable def twistedFrob {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (γ : L) : Module.End F L := (LinearMap.mulLeft F γ).comp σ.toLinearMap

private lemma twistedFrob_apply {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (γ x : L) : twistedFrob σ γ x = γ * σ x := rfl

private lemma twistedFrob_pow_mul {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (γ : L) (m : ℕ) (c x : L) :
    (twistedFrob σ γ ^ m) (c * x) = (σ ^ m) c * (twistedFrob σ γ ^ m) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [end_pow_succ', ih, twistedFrob_apply, map_mul, pow_succ', AlgEquiv.mul_apply,
      ← mul_assoc, mul_comm γ, mul_assoc, ← twistedFrob_apply, ← end_pow_succ']

private noncomputable def twistedEval {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (γ : L) {k : ℕ} (a : Fin k → L) : Module.End F L :=
  ∑ i : Fin k, (LinearMap.mulLeft F (a i)).comp (twistedFrob σ γ ^ i.val)

private lemma twistedEval_apply {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (γ : L) {k : ℕ} (a : Fin k → L) (x : L) :
    twistedEval σ γ a x = ∑ i : Fin k, a i * (twistedFrob σ γ ^ i.val) x := by
  simp [twistedEval]

private lemma twistedEval_div {F L : Type*} [Field F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (β : L) : ∀ {k : ℕ} (a : Fin (k + 1) → L), ∃ (b : Fin k → L) (r : L),
      (∀ hk : 0 < k, b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = a ⟨k, Nat.lt_succ_self k⟩) ∧
      ∀ (γ x : L), twistedEval σ γ a x =
        twistedEval σ γ b (twistedFrob σ γ x - β * x) + r * x
  | 0, a => ⟨Fin.elim0, a 0, fun h ↦ (Nat.lt_irrefl 0 h).elim,
      fun γ x ↦ by simp [twistedEval_apply]⟩
  | k + 1, a => by
    let a_top := a (Fin.last (k + 1))
    let a' : Fin (k + 1) → L := fun i ↦
      a i.castSucc + if i = Fin.last k then a_top * (σ ^ k) β else 0
    obtain ⟨b', r, _, hdiv⟩ := twistedEval_div σ β a'; let b : Fin (k + 1) → L := Fin.snoc b' a_top
    refine ⟨b, r, fun _ ↦ Fin.snoc_last (α := fun _ ↦ L) a_top b', fun γ x ↦ ?_⟩
    set z := twistedFrob σ γ x - β * x
    have hb_eval : twistedEval σ γ b z =
        twistedEval σ γ b' z + a_top * (twistedFrob σ γ ^ k) z := by
      simp only [twistedEval_apply, Fin.sum_univ_castSucc, b, Fin.snoc_castSucc,
        Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    have hTz : (twistedFrob σ γ ^ k) z =
        (twistedFrob σ γ ^ (k + 1)) x - (σ ^ k) β * (twistedFrob σ γ ^ k) x := by
      dsimp only [z]; rw [map_sub, twistedFrob_pow_mul, ← end_pow_succ]
    have ha'_eval : twistedEval σ γ a' x =
        (∑ i : Fin (k + 1), a i.castSucc * (twistedFrob σ γ ^ i.val) x) +
          a_top * (σ ^ k) β * (twistedFrob σ γ ^ k) x := by
      simp only [twistedEval_apply, a', add_mul, Finset.sum_add_distrib, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.val_last]
    have ha_eval : twistedEval σ γ a x =
        (∑ i : Fin (k + 1), a i.castSucc * (twistedFrob σ γ ^ i.val) x) +
          a_top * (twistedFrob σ γ ^ (k + 1)) x := by
      simp only [twistedEval_apply, Fin.sum_univ_castSucc, Fin.val_castSucc,
        Fin.val_last, a_top]
    have h1 := hdiv γ x; rw [ha_eval, hb_eval, hTz]; linear_combination h1 - ha'_eval

private theorem sum_finrank_ker_twistedEval_le {F L : Type*} [Field F] [Field L]
    [Algebra F L] [FiniteDimensional F L] (σ : L ≃ₐ[F] L)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L)) {M p : ℕ}
    (hσ_pow : ∀ x : L, x ≠ 0 → (σ x) ^ M = x ^ M) (γ : Fin p → L) (hγ_ne : ∀ s : Fin p, γ s ≠ 0)
    (hγ_inj : ∀ s₁ s₂ : Fin p, (γ s₁) ^ M = (γ s₂) ^ M → s₁ = s₂) :
    ∀ {k : ℕ} (a : Fin (k + 1) → L), a ≠ 0 →
      ∑ s : Fin p, Module.finrank F (LinearMap.ker (twistedEval σ (γ s) a)) ≤ k
  | 0, a, ha => by
    have ha0 : a 0 ≠ 0 := fun h0 ↦ ha (funext fun i ↦ by rw [Fin.eq_zero i, h0]; rfl)
    suffices ∀ s : Fin p, Module.finrank F (LinearMap.ker (twistedEval σ (γ s) a)) = 0 by
      simp [this]
    intro s; suffices LinearMap.ker (twistedEval σ (γ s) a) = ⊥ by rw [this, finrank_bot]
    rw [Submodule.eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker, twistedEval_apply, Fin.sum_univ_one] at hx
    exact (mul_eq_zero.mp hx).resolve_left ha0
  | k + 1, a, ha => by
    by_cases htop : a (Fin.last (k + 1)) = 0
    · have heq : ∀ s : Fin p,
          twistedEval σ (γ s) a = twistedEval σ (γ s) (a ∘ Fin.castSucc) := by
        intro s; ext x; simp [twistedEval_apply, Fin.sum_univ_castSucc, htop]
      have hne' : a ∘ Fin.castSucc ≠ 0 := fun h0 ↦
        ha (funext fun i ↦ Fin.lastCases htop (congr_fun h0) i)
      rw [Finset.sum_congr rfl fun s _ ↦ by rw [heq s]]
      exact (sum_finrank_ker_twistedEval_le σ hfix hσ_pow γ hγ_ne hγ_inj
        (a ∘ Fin.castSucc) hne').trans (Nat.le_succ k)
    · by_cases hex : ∃ s : Fin p, LinearMap.ker (twistedEval σ (γ s) a) ≠ ⊥
      · rcases hex with ⟨s₀, hs₀⟩
        obtain ⟨y, hy_ker, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs₀
        let β : L := twistedFrob σ (γ s₀) y / y
        obtain ⟨b, r, hb_top, hdiv⟩ := twistedEval_div σ β a
        have hr0 : r = 0 := by
          have h := hdiv (γ s₀) y
          have hzy : twistedFrob σ (γ s₀) y - β * y = 0 := by
            dsimp [β]; rw [div_mul_cancel₀ _ hy0, sub_self]
          rw [LinearMap.mem_ker.mp hy_ker, hzy, map_zero, zero_add] at h
          exact (mul_eq_zero.mp h.symm).resolve_right hy0
        let g : Fin p → Module.End F L := fun s ↦ twistedFrob σ (γ s) - LinearMap.mulLeft F β
        have hfactor : ∀ s : Fin p,
            twistedEval σ (γ s) a = (twistedEval σ (γ s) b).comp (g s) := by
          intro s; ext x; simpa [hr0, g] using hdiv (γ s) x
        have hker_comp : ∀ s : Fin p,
            Module.finrank F (LinearMap.ker (twistedEval σ (γ s) a)) ≤
              Module.finrank F (LinearMap.ker (g s)) +
                Module.finrank F (LinearMap.ker (twistedEval σ (γ s) b)) := fun s ↦ by
          rw [hfactor s]
          exact (finrank_le_inf_ker_add _ (g s) _ fun _ hx ↦
            LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx)).trans
            (Nat.add_le_add_right (Submodule.finrank_mono inf_le_right) _)
        have hker_g_s₀ : Module.finrank F (LinearMap.ker (g s₀)) ≤ 1 := by
          have hsub : LinearMap.ker (g s₀) ≤ Submodule.span F ({y} : Set L) := fun x hx ↦ by
            have hgx : γ s₀ * σ x = (γ s₀ * σ y / y) * x :=
              sub_eq_zero.mp (by simpa [g, β, twistedFrob_apply] using LinearMap.mem_ker.mp hx)
            have hσx : σ x = (σ y / y) * x := mul_left_cancel₀ (hγ_ne s₀) (hgx.trans (by ring))
            have hσy : σ y ≠ 0 := fun h0 ↦ hy0 (σ.injective (h0.trans (map_zero σ).symm))
            obtain ⟨c, hc⟩ := hfix (x / y) (by rw [map_div₀, hσx]; field_simp [hy0, hσy])
            have hxy : x = c • y := by rw [Algebra.smul_def, hc]; field_simp [hy0]
            rw [hxy]; exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton y))
          exact (Submodule.finrank_mono hsub).trans_eq (finrank_span_singleton hy0)
        have hker_g_ne : ∀ s ≠ s₀, Module.finrank F (LinearMap.ker (g s)) = 0 := fun s hs ↦ by
          suffices LinearMap.ker (g s) = ⊥ by rw [this, finrank_bot]
          rw [Submodule.eq_bot_iff]; intro x hx; by_contra hx0
          have hgx : γ s * σ x = (γ s₀ * σ y / y) * x :=
            sub_eq_zero.mp (by simpa [g, β, twistedFrob_apply] using LinearMap.mem_ker.mp hx)
          have hmul : γ s * y * σ x = γ s₀ * x * σ y := by
            calc γ s * y * σ x = (γ s * σ x) * y := by ring
              _ = (γ s₀ * σ y / y) * x * y := by rw [hgx]
              _ = γ s₀ * x * σ y := by field_simp [hy0]
          have hpow := congrArg (· ^ M) hmul
          simp only [mul_pow, hσ_pow x hx0, hσ_pow y hy0] at hpow
          have hxyM : y ^ M * x ^ M ≠ 0 := mul_ne_zero (pow_ne_zero M hy0) (pow_ne_zero M hx0)
          exact hs (hγ_inj s s₀ (mul_right_cancel₀ hxyM (by linear_combination hpow)))
        have hsum_g : ∑ s : Fin p, Module.finrank F (LinearMap.ker (g s)) ≤ 1 := by
          rw [Finset.sum_eq_single s₀ (fun s _ hs ↦ hker_g_ne s hs)
            (fun h ↦ (h (Finset.mem_univ s₀)).elim)]; exact hker_g_s₀
        have hb_ne : b ≠ 0 := fun h0 ↦
          htop ((hb_top (Nat.succ_pos k)).symm.trans (congr_fun h0 ⟨k, Nat.lt_succ_self k⟩))
        have hih := sum_finrank_ker_twistedEval_le σ hfix hσ_pow γ hγ_ne hγ_inj b hb_ne
        calc ∑ s : Fin p, Module.finrank F (LinearMap.ker (twistedEval σ (γ s) a))
            ≤ ∑ s : Fin p, (Module.finrank F (LinearMap.ker (g s)) +
                Module.finrank F (LinearMap.ker (twistedEval σ (γ s) b))) :=
              Finset.sum_le_sum fun s _ ↦ hker_comp s
          _ = ∑ s : Fin p, Module.finrank F (LinearMap.ker (g s)) +
              ∑ s : Fin p, Module.finrank F (LinearMap.ker (twistedEval σ (γ s) b)) :=
              Finset.sum_add_distrib
          _ ≤ k + 1 := by omega
      · push Not at hex
        have h0 : ∀ s : Fin p,
            Module.finrank F (LinearMap.ker (twistedEval σ (γ s) a)) = 0 :=
          fun s ↦ by rw [hex s, finrank_bot]
        simp [h0]

/-- Evaluating a nonzero skew polynomial $f \in L[\sigma]_{< l}$ at $n$ $F$-linearly independent
points $\alpha_0, \dots, \alpha_{n-1} \in L$ produces an $m' \times n$ matrix of rank at least
$n + 1 - l$. -/
lemma le_rank_basisColsToMatrix_skewPolyEval {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] {m m' n l : ℕ} (b : Module.Basis (Fin m) F L) (hmm' : m ≤ m')
    (σ : L ≃ₐ[F] L) (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L))
    (α : Fin n → L) (hα : LinearIndependent F α) (hl_pos : 1 ≤ l) (hln : l ≤ n)
    (a : Fin l → L) (ha : a ≠ 0) :
    n + 1 - l ≤
      (basisColsToMatrix b m' n (fun j ↦ RankMetric.skewPolyEval F σ a (α j))).rank := by
  set k := l - 1
  have hkl : k + 1 = l := by omega
  let a' : Fin (k + 1) → L := a ∘ Fin.cast hkl
  have ha'_ne : a' ≠ 0 := fun h0 ↦ ha (funext fun i ↦ congr_fun h0 (Fin.cast hkl.symm i))
  have ha'_eq : ∀ x : L, RankMetric.skewPolyEval F σ a x = RankMetric.skewPolyEval F σ a' x :=
    fun x ↦ by
      simp only [RankMetric.skewPolyEval_apply, a']
      exact (Equiv.sum_comp (Fin.castOrderIso hkl).toEquiv
        (fun i : Fin l ↦ a i * (σ ^ i.val) x)).symm
  let M := basisColsToMatrix b m' n (fun j ↦ RankMetric.skewPolyEval F σ a (α j))
  let linComb : (Fin n → F) →ₗ[F] L :=
    { toFun := fun v ↦ ∑ j : Fin n, v j • α j
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [Finset.smul_sum, mul_smul] }
  have hlinComb_inj : Function.Injective linComb :=
    injective_of_map_eq_zero linComb fun v hv ↦ funext (Fintype.linearIndependent_iff.mp hα v hv)
  have hker_sub : (LinearMap.ker M.mulVecLin).map linComb ≤
      LinearMap.ker (RankMetric.skewPolyEval F σ a') := by
    rintro _ ⟨v, hv, rfl⟩; rw [LinearMap.mem_ker]
    have hv' := (mem_ker_basisColsToMatrix_mulVecLin_iff b hmm' _ v).mp hv
    simp_rw [ha'_eq] at hv'; simpa [linComb, map_sum, map_smul] using hv'
  have hpow : ∀ m : ℕ, twistedFrob σ 1 ^ m = (σ ^ m).toLinearMap := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => ext x; simp [pow_succ', ih, twistedFrob_apply]
  have htw : twistedEval σ 1 a' = RankMetric.skewPolyEval F σ a' := by
    ext x; simp [twistedEval_apply, RankMetric.skewPolyEval_apply, hpow]
  have h1block := sum_finrank_ker_twistedEval_le σ hfix (M := 0) (p := 1)
    (fun _ _ ↦ by simp) (fun _ ↦ 1) (fun _ ↦ one_ne_zero) (fun _ _ _ ↦ Subsingleton.elim _ _)
    a' ha'_ne
  rw [Fin.sum_univ_one, htw] at h1block
  have hker_le : Module.finrank F (LinearMap.ker M.mulVecLin) ≤ k :=
    (Submodule.equivMapOfInjective linComb hlinComb_inj
      (LinearMap.ker M.mulVecLin)).finrank_eq.trans_le
      ((Submodule.finrank_mono hker_sub).trans h1block)
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  have hMrank : M.rank = Module.finrank F (LinearMap.range M.mulVecLin) := rfl
  change n + 1 - l ≤ M.rank; omega

/-! ### 3. Adapted Bases, Lemma 2.6, Lemma 2.5, and MRD -/

/-- The $F$-subspace of $L$ spanned by the first $h$ basis vectors of $b$. -/
noncomputable def prefixSpan {F L : Type*} [Field F] [AddCommGroup L] [Module F L] {m : ℕ}
    (b : Module.Basis (Fin m) F L) (h : ℕ) : Submodule F L :=
  Submodule.span F (b '' {i : Fin m | i.val < h})

lemma mem_prefixSpan_iff_equivFun_eq_zero {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    {m : ℕ} (b : Module.Basis (Fin m) F L) (h : ℕ) (x : L) :
    x ∈ prefixSpan b h ↔ ∀ i : Fin m, h ≤ i.val → b.equivFun x i = 0 := by
  let S : Set (Fin m) := {i : Fin m | i.val < h}
  change x ∈ Submodule.span F (b '' S) ↔ _; constructor
  · intro hx i hi
    have hmem : b.equivFun x ∈ (Submodule.span F (b '' S)).map b.equivFun.toLinearMap :=
      Submodule.mem_map_of_mem hx
    rw [Submodule.map_span, ← Set.image_comp] at hmem
    let W : Submodule F (Fin m → F) :=
      { carrier := {f | ∀ j : Fin m, h ≤ j.val → f j = 0}
        add_mem' := fun hf hg j hj ↦ by simp [hf j hj, hg j hj]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun c _ hf j hj ↦ by simp [hf j hj] }
    have hsub : (b.equivFun ∘ b) '' S ⊆ W := by
      rintro _ ⟨j, hj, rfl⟩ k hk
      simp only [Function.comp_apply, Module.Basis.equivFun_apply, Module.Basis.repr_self]
      exact Finsupp.single_eq_of_ne (fun hjk ↦ by subst hjk; exact not_lt_of_ge hk hj)
    exact Submodule.span_le.mpr hsub hmem i hi
  · intro hzero; rw [← b.sum_equivFun x]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i.val < h
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [hzero i (not_lt.mp hi), zero_smul]; exact Submodule.zero_mem _

lemma finrank_prefixSpan {F L : Type*} [Field F] [AddCommGroup L] [Module F L] {m h : ℕ}
    (b : Module.Basis (Fin m) F L) (hh : h ≤ m) : Module.finrank F (prefixSpan b h) = h := by
  let ι : Fin h ↪ Fin m :=
    ⟨fun r ↦ ⟨r.val, lt_of_lt_of_le r.isLt hh⟩, fun _ _ hr ↦ Fin.ext (Fin.mk.inj_iff.mp hr)⟩
  have himg : b '' {i : Fin m | i.val < h} = Set.range (b ∘ ι) := by
    ext x; simp only [Set.mem_image, Set.mem_range, Function.comp_apply, ι]
    exact ⟨fun ⟨i, hi, hxi⟩ ↦ ⟨⟨i.val, hi⟩, hxi⟩,
      fun ⟨r, hxr⟩ ↦ ⟨⟨r.val, lt_of_lt_of_le r.isLt hh⟩, r.isLt, hxr⟩⟩
  unfold prefixSpan
  rw [himg, finrank_span_eq_card (b.linearIndependent.comp ι ι.injective), Fintype.card_fin]

/-- Any $[\mathcal{F}, k', \delta]_q$ FDRMC contains an $[\mathcal{F}, k, \delta]_q$ FDRMC for every
$k \le k'$. -/
theorem IsFDRMC.exists_of_le {F : Type*} [Field F] {m n k k' δ : ℕ} {D : RectFerrersDiagram m n}
    {C' : Submodule F (Matrix (Fin m) (Fin n) F)} (hC' : IsFDRMC F D k' δ C') (hk : k ≤ k') :
    ∃ C : Submodule F (Matrix (Fin m) (Fin n) F), IsFDRMC F D k δ C := by
  have : FiniteDimensional F C' :=
    Module.finite_of_rank_eq_nat (by rw [← Module.finrank_eq_rank, hC'.2.1])
  let b : Module.Basis (Fin k') F C' :=
    (Module.finBasis F C').reindex (Fintype.equivOfCardEq (by simp [hC'.2.1]))
  refine ⟨(prefixSpan b k).map C'.subtype, ?_⟩; rw [isFDRMC_iff]
  exact ⟨by rintro _ ⟨x, _, rfl⟩; exact hC'.1 x.2,
    by rw [Submodule.finrank_map_subtype_eq, finrank_prefixSpan b hk],
    by rintro _ ⟨x, _, rfl⟩ hne; exact hC'.2.2 x.1 x.2 hne⟩

private lemma finrank_pi_prefix {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    [FiniteDimensional F L] {m m' n : ℕ} (b : Module.Basis (Fin m) F L)
    (D : RectFerrersDiagram m' n) {l : ℕ} (hln : l ≤ n)
    (hle : ∀ i : Fin l, D.colHeight ⟨i.val, lt_of_lt_of_le i.isLt hln⟩ ≤ m) :
    Module.finrank F (∀ i : Fin l, prefixSpan b (D.colHeight ⟨i.val, lt_of_lt_of_le i.isLt hln⟩)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < l), D.colHeight j := by
  rw [Module.finrank_pi_fintype]
  have h1 : ∀ i : Fin l,
      Module.finrank F (prefixSpan b (D.colHeight ⟨i.val, lt_of_lt_of_le i.isLt hln⟩)) =
        D.colHeight ⟨i.val, lt_of_lt_of_le i.isLt hln⟩ := fun i ↦ finrank_prefixSpan b (hle i)
  simp_rw [h1]
  exact Finset.sum_bij (fun (i : Fin l) _ ↦ (⟨i.val, lt_of_lt_of_le i.isLt hln⟩ : Fin n))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h))
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

lemma basisColsToMatrix_mem_matrixSpace {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    {m m' n : ℕ} (b : Module.Basis (Fin m) F L) (D : RectFerrersDiagram m' n) (w : Fin n → L)
    (hw : ∀ j : Fin n, w j ∈ prefixSpan b (D.colHeight j)) :
    basisColsToMatrix b m' n w ∈ D.matrixSpace F := by
  rw [RectFerrersDiagram.mem_matrixSpace_iff]; intro i j hij; rw [basisColsToMatrix_apply]
  split_ifs with hi
  · exact (mem_prefixSpan_iff_equivFun_eq_zero b (D.colHeight j) (w j)).mp (hw j) ⟨i.val, hi⟩ hij
  · rfl

/-- Given a monotone chain of subspaces $T : \mathbb{N} \to \text{Submodule } F L$ with
$\dim_F(T(h)) \ge h$ for all $h \le m = \dim_F L$, there exists an adapted basis
$b : \text{Basis } (\text{Fin } m) F L$ such that `prefixSpan b h ≤ T h` for all $h \le m$. -/
lemma exists_basis_prefixSpan_le {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    [FiniteDimensional F L] {m : ℕ} (hm : Module.finrank F L = m) (T : ℕ → Submodule F L)
    (hT_mono : Monotone T) (hT_dim : ∀ h ≤ m, h ≤ Module.finrank F (T h)) :
    ∃ b : Module.Basis (Fin m) F L, ∀ h ≤ m, prefixSpan b h ≤ T h := by
  have hstep : ∀ k ≤ m, ∃ v : Fin k → L,
      LinearIndependent F v ∧ ∀ r : Fin k, v r ∈ T (r.val + 1) := by
    intro k; induction k with
    | zero => intro _; exact ⟨Fin.elim0, linearIndependent_empty_type, fun r ↦ r.elim0⟩
    | succ k ih =>
      intro hk; obtain ⟨v, hv_li, hv_mem⟩ := ih (Nat.le_of_succ_le hk)
      let S := Submodule.span F (Set.range v)
      have hS_dim : Module.finrank F S = k := by rw [finrank_span_eq_card hv_li, Fintype.card_fin]
      have hnot_le : ¬ T (k + 1) ≤ S := fun hle ↦ by
        have := Submodule.finrank_mono hle; have := hT_dim (k + 1) hk; omega
      obtain ⟨x, hxT, hxS⟩ : ∃ x ∈ T (k + 1), x ∉ S := by
        by_contra hall; push Not at hall; exact hnot_le fun x hx ↦ hall x hx
      let v' : Fin (k + 1) → L := Fin.snoc v x
      have hv'_li : LinearIndependent F v' := by
        have hopt : LinearIndependent F (fun o : Option (Fin k) ↦ o.casesOn' x v) :=
          linearIndependent_option'.mpr ⟨hv_li, hxS⟩
        let e : Fin (k + 1) ≃ Option (Fin k) := finSuccEquivLast
        have hcomp : (fun o : Option (Fin k) ↦ o.casesOn' x v) ∘ e = v' := by
          ext r; refine Fin.lastCases (by simp [v', e]) (fun i ↦ by simp [v', e]) r
        exact hcomp ▸ hopt.comp e e.injective
      refine ⟨v', hv'_li, fun r ↦ Fin.lastCases (by simpa [v'] using hxT)
        (fun i ↦ by simpa [v'] using hv_mem i) r⟩
  obtain ⟨v, hv_li, hv_mem⟩ := hstep m le_rfl
  have htop : Submodule.span F (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hv_li).trans (by rw [Fintype.card_fin, hm]))
  let b : Module.Basis (Fin m) F L := Module.Basis.mk hv_li htop.ge
  refine ⟨b, fun h _ ↦ ?_⟩; rw [prefixSpan, Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
  change b i ∈ T h; rw [Module.Basis.mk_apply]; exact hT_mono (Nat.succ_le_of_lt hi) (hv_mem i)

private lemma exists_basis_prefix_fin {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
    [FiniteDimensional F L] {m n : ℕ} (hm : Module.finrank F L = m) (c : Fin n → ℕ)
    (U : Fin n → Submodule F L) (hc_le : ∀ j, c j ≤ m) (hU_mono : Monotone U)
    (hU_dim : ∀ j, c j ≤ Module.finrank F (U j)) :
    ∃ b : Module.Basis (Fin m) F L, ∀ j : Fin n, prefixSpan b (c j) ≤ U j := by
  let T : ℕ → Submodule F L := fun h ↦ ⨅ j : {j : Fin n // h ≤ c j}, U j.1
  have hT_mono : Monotone T := fun h₁ h₂ hh ↦ le_iInf fun ⟨j, hj⟩ ↦
    iInf_le (fun j' : {j' : Fin n // h₁ ≤ c j'} ↦ U j'.1) ⟨j, le_trans hh hj⟩
  have hT_dim : ∀ h ≤ m, h ≤ Module.finrank F (T h) := fun h hle ↦ by
    by_cases hex : ∃ j : Fin n, h ≤ c j
    · let S := Finset.univ.filter (fun j : Fin n ↦ h ≤ c j)
      have hS : S.Nonempty := let ⟨j, hj⟩ := hex; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let j₀ := S.min' hS; have hj₀ : h ≤ c j₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      have hle_T : U j₀ ≤ T h := le_iInf fun ⟨j, hj⟩ ↦
        hU_mono (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
      exact le_trans hj₀ (le_trans (hU_dim j₀) (Submodule.finrank_mono hle_T))
    · push Not at hex
      have : IsEmpty {j : Fin n // h ≤ c j} := ⟨fun ⟨j, hj⟩ ↦ not_lt_of_ge hj (hex j)⟩
      have hTeq : T h = ⊤ := iInf_of_empty _; rw [hTeq, finrank_top, hm]; exact hle
  obtain ⟨b, hb⟩ := exists_basis_prefixSpan_le hm T hT_mono hT_dim
  exact ⟨b, fun j ↦ le_trans (hb (c j) (hc_le j))
    (iInf_le (fun j' : {j' : Fin n // c j ≤ c j'} ↦ U j'.1) ⟨j, le_rfl⟩)⟩

private noncomputable def skewPolyEvalPrefixEquiv {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (σ : L ≃ₐ[F] L)
    (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L)) (E : Submodule F L)
    (hE_mul : ∀ x ∈ E, ∀ y ∈ E, x * y ∈ E) (hE_σ : ∀ x ∈ E, σ x ∈ E) {l : ℕ} (α : Fin l → L)
    (hα_mem : ∀ i : Fin l, α i ∈ E) (hα_li : LinearIndependent F α) :
    (Fin l → E) ≃ₗ[F] (Fin l → E) := by
  have hE_σpow : ∀ m : ℕ, ∀ x ∈ E, (σ ^ m) x ∈ E := fun m ↦ by
    induction m with
    | zero => intro x hx; simpa using hx
    | succ m ih => intro x hx; rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (hE_σ x hx)
  let ev : (Fin l → E) →ₗ[F] (Fin l → E) :=
    { toFun := fun a j ↦ ⟨RankMetric.skewPolyEval F σ (fun k ↦ (a k).1) (α j), by
        rw [RankMetric.skewPolyEval_apply]
        exact Submodule.sum_mem E fun k _ ↦ hE_mul _ (a k).2 _ (hE_σpow k.val (α j) (hα_mem j))⟩
      map_add' := fun a₁ a₂ ↦ by
        ext j; simp [RankMetric.skewPolyEval_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        ext j; simp only [RankMetric.skewPolyEval_apply, Pi.smul_apply,
          Submodule.coe_smul_of_tower, smul_mul_assoc]
        change ∑ x : Fin l, c • ((a x).1 * (σ ^ x.val) (α j)) =
          c • ∑ x : Fin l, (a x).1 * (σ ^ x.val) (α j)
        rw [← Finset.smul_sum] }
  have hinj : Function.Injective ev := injective_of_map_eq_zero ev fun a ha0 ↦ by
    by_contra hne; rcases Nat.eq_zero_or_pos l with rfl | hl1
    · exact hne (Subsingleton.elim _ _)
    · have ha_ne : (fun k : Fin l ↦ (a k).1) ≠ 0 := fun h ↦
        hne (funext fun k ↦ Subtype.ext (congr_fun h k))
      let m := Module.finrank F L
      let b : Module.Basis (Fin m) F L :=
        (Module.finBasis F L).reindex (Fintype.equivOfCardEq (by simp [m]))
      have hrank := le_rank_basisColsToMatrix_skewPolyEval b le_rfl σ hfix α hα_li hl1 le_rfl
        (fun k ↦ (a k).1) ha_ne
      have hw0 : (fun j ↦ RankMetric.skewPolyEval F σ (fun k ↦ (a k).1) (α j)) = 0 :=
        funext fun j ↦ congrArg Subtype.val (congr_fun ha0 j)
      rw [hw0, map_zero, Matrix.rank_zero] at hrank; omega
  exact LinearEquiv.ofBijective ev ⟨hinj, LinearMap.surjective_of_injective hinj⟩

private lemma mkOptimalFDRMC_basis {F L : Type*} [Field F] [Field L]
    [Algebra F L] [FiniteDimensional F L] {m M n δ : ℕ} (D : RectFerrersDiagram m n)
    (hδ : 1 ≤ δ) (hδn : δ ≤ n) (hMm : M ≤ m) (b : Module.Basis (Fin M) F L)
    (σ : L ≃ₐ[F] L) (hfix : ∀ x : L, σ x = x → x ∈ Set.range (algebraMap F L))
    (α : Fin n → L) (hα : LinearIndependent F α)
    (E : Submodule F L) (hE_mul : ∀ x ∈ E, ∀ y ∈ E, x * y ∈ E) (hE_σ : ∀ x ∈ E, σ x ∈ E)
    (hα_mem : ∀ i : Fin (n - (δ - 1)), α ⟨i.val, by omega⟩ ∈ E)
    (hγ_le : ∀ i : Fin (n - (δ - 1)), D.colHeight ⟨i.val, by omega⟩ ≤ M)
    (hleft : ∀ i : Fin (n - (δ - 1)), prefixSpan b (D.colHeight ⟨i.val, by omega⟩) ≤ E)
    (hright : ∀ j : Fin n, n - (δ - 1) ≤ j.val → ∀ a : Fin (n - (δ - 1)) → E,
      (∀ i : Fin (n - (δ - 1)),
        RankMetric.skewPolyEval F σ (fun k ↦ (a k).1) (α ⟨i.val, by omega⟩) ∈
          prefixSpan b (D.colHeight ⟨i.val, by omega⟩)) →
      RankMetric.skewPolyEval F σ (fun k ↦ (a k).1) (α j) ∈ prefixSpan b (D.colHeight j)) :
    ∃ C : Submodule F (Matrix (Fin m) (Fin n) F), IsOptimalFDRMC F D δ C ∧
      IsFDRMC F D
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - (δ - 1)), D.colHeight j) δ C := by
  set l := n - (δ - 1)
  have hl1 : 1 ≤ l := by omega
  have hln : l ≤ n := by omega
  let ι_l : Fin l ↪ Fin n :=
    ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hln⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h)⟩
  let α_l : Fin l → L := α ∘ ι_l; have hα_l : LinearIndependent F α_l := hα.comp ι_l ι_l.injective
  let evEquiv := skewPolyEvalPrefixEquiv σ hfix E hE_mul hE_σ α_l hα_mem hα_l
  let V := ∀ i : Fin l, prefixSpan b (D.colHeight ⟨i.val, lt_of_lt_of_le i.isLt hln⟩)
  let ιV : V →ₗ[F] (Fin l → E) :=
    { toFun := fun u i ↦ ⟨(u i).1, hleft i (u i).2⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  let evMap : (Fin l → E) →ₗ[F] (Fin n → L) :=
    { toFun := fun a j ↦ RankMetric.skewPolyEval F σ (fun k ↦ (a k).1) (α j)
      map_add' := fun a₁ a₂ ↦ by
        ext j; simp [RankMetric.skewPolyEval_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        ext j; simp only [RankMetric.skewPolyEval_apply, Pi.smul_apply,
          Submodule.coe_smul_of_tower, smul_mul_assoc]
        rw [← Finset.smul_sum]; rfl }
  let Φ : V →ₗ[F] Matrix (Fin m) (Fin n) F :=
    (((basisColsToMatrix b m n).comp evMap).comp evEquiv.symm.toLinearMap).comp ιV
  have hev_left : ∀ (u : V) (i : Fin l),
      RankMetric.skewPolyEval F σ (fun k ↦ ((evEquiv.symm (ιV u)) k).1) (α_l i) = (u i).1 :=
    fun u i ↦ congrArg Subtype.val (congr_fun (evEquiv.apply_symm_apply (ιV u)) i)
  refine mkOptimalFDRMC D hδ Φ (fun u ↦ ?_) (fun u hu ↦ ?_)
    (finrank_pi_prefix b D hln hγ_le)
  · refine basisColsToMatrix_mem_matrixSpace b D _ fun j ↦ ?_
    by_cases hj : j.val < l
    · change RankMetric.skewPolyEval F σ (fun k ↦ ((evEquiv.symm (ιV u)) k).1)
        (α_l ⟨j.val, hj⟩) ∈ _
      rw [hev_left u ⟨j.val, hj⟩]; exact (u ⟨j.val, hj⟩).2
    · exact hright j (not_lt.mp hj) (evEquiv.symm (ιV u)) fun i ↦ by
        change RankMetric.skewPolyEval F σ _ (α_l i) ∈ _; rw [hev_left u i]; exact (u i).2
  · have hιu : ιV u ≠ 0 := fun h0 ↦ hu (funext fun i ↦ Subtype.ext (by
      have hi := congrArg Subtype.val (congr_fun h0 i); exact hi))
    have hev_ne : evEquiv.symm (ιV u) ≠ 0 :=
      fun h0 ↦ hιu (evEquiv.symm.injective (h0.trans (map_zero _).symm))
    have ha_ne : (fun k ↦ ((evEquiv.symm (ιV u)) k).1) ≠ 0 :=
      fun h0 ↦ hev_ne (funext fun k ↦ Subtype.ext (congr_fun h0 k))
    have h := le_rank_basisColsToMatrix_skewPolyEval b hMm σ hfix α hα hl1 hln
      (fun k ↦ ((evEquiv.symm (ιV u)) k).1) ha_ne
    rwa [show n + 1 - l = δ by omega] at h

/-- **Lemma 2.6 (`\label{stcons}`, Antrobus--Gluesing-Luerssen construction)**: let
$\mathcal{F} = [\gamma_1, \dots, \gamma_n]$ be an $m \times n$ Ferrers diagram with $m \ge n$,
$1 \le \delta \le n$, $l = n - \delta + 1$, and $\varepsilon = \sum_{j \ge l} (m - \gamma_j)$. If
$\gamma_i + \varepsilon (l - i) \le \gamma_l$ for all $0 \le i < l$ (0-indexed), then there exists
an optimal $[\mathcal{F}, \sum_{i < l} \gamma_i, \delta]_q$ FDRMC over any finite field $F$. -/
theorem exists_isOptimalFDRMC_of_missing_dots_le (F : Type*) [Field F] [Finite F] {m n : ℕ}
    (D : RectFerrersDiagram m n) (hmn : n ≤ m) {δ : ℕ} (hδ : 1 ≤ δ) (hδn : δ ≤ n)
    (hcol : ∀ i : Fin n, i.val < n - (δ - 1) → ∀ hl : n - (δ - 1) < n,
      D.colHeight i +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - (δ - 1) ≤ j.val), (m - D.colHeight j)) *
          (n - (δ - 1) - i.val) ≤ D.colHeight ⟨n - (δ - 1), hl⟩) :
    ∃ C : Submodule F (Matrix (Fin m) (Fin n) F), IsOptimalFDRMC F D δ C ∧
      IsFDRMC F D
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - (δ - 1)), D.colHeight j) δ C := by
  classical
  obtain ⟨L, _, _, _, _, hdeg, σ, _, hfix⟩ := exists_fieldExt F (by omega : 1 ≤ m)
  let b₀ : Module.Basis (Fin m) F L :=
    (Module.finBasis F L).reindex (Fintype.equivOfCardEq (by simp [hdeg]))
  set l := n - (δ - 1)
  have hl1 : 1 ≤ l := by omega
  have hln : l ≤ n := by omega
  let ι_n : Fin n ↪ Fin m :=
    ⟨fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h)⟩
  let α : Fin n → L := b₀ ∘ ι_n
  have hα : LinearIndependent F α := b₀.linearIndependent.comp ι_n ι_n.injective
  let ι_l : Fin l ↪ Fin n :=
    ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hln⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h)⟩
  let α_l : Fin l → L := α ∘ ι_l; have hα_l : LinearIndependent F α_l := hα.comp ι_l ι_l.injective
  have hP_exists : ∃ P : Fin l → Fin n → L, ∀ (a : Fin l → L) (j : Fin n),
      RankMetric.skewPolyEval F σ a (α j) =
        ∑ i : Fin l, RankMetric.skewPolyEval F σ a (α_l i) * P i j := by
    let evL : (Fin l → L) →ₗ[L] (Fin l → L) :=
      { toFun := fun a i ↦ RankMetric.skewPolyEval F σ a (α_l i)
        map_add' := fun a₁ a₂ ↦ by
          ext i; simp [RankMetric.skewPolyEval_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c a ↦ by
          ext i; simp [RankMetric.skewPolyEval_apply, Finset.mul_sum, mul_assoc] }
    have hevL_inj : Function.Injective evL := LinearMap.ker_eq_bot.mp <| by
      rw [Submodule.eq_bot_iff]; intro a ha0; by_contra hne
      have hrank := le_rank_basisColsToMatrix_skewPolyEval b₀ le_rfl σ
        (fun x hx ↦ (hfix x).mp hx) α_l hα_l hl1 le_rfl a hne
      change l + 1 - l ≤ (basisColsToMatrix b₀ m l (evL a)).rank at hrank
      rw [ha0, map_zero, Matrix.rank_zero] at hrank; omega
    let evLEquiv : (Fin l → L) ≃ₗ[L] (Fin l → L) :=
      LinearEquiv.ofBijective evL ⟨hevL_inj, LinearMap.surjective_of_injective hevL_inj⟩
    let fullEv : (Fin l → L) →ₗ[L] (Fin n → L) :=
      { toFun := fun a j ↦ RankMetric.skewPolyEval F σ a (α j)
        map_add' := fun a₁ a₂ ↦ by
          ext j; simp [RankMetric.skewPolyEval_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c a ↦ by
          ext j; simp [RankMetric.skewPolyEval_apply, Finset.mul_sum, mul_assoc] }
    let sysL : (Fin l → L) →ₗ[L] (Fin n → L) := fullEv.comp evLEquiv.symm.toLinearMap
    refine ⟨fun i j ↦ sysL (Pi.single i 1) j, fun a j ↦ ?_⟩
    have hu : evL a = ∑ i : Fin l, evL a i • Pi.single i (1 : L) := by ext i; simp [Pi.single_apply]
    change fullEv a j = _; have hsymm : evLEquiv.symm (evL a) = a := evLEquiv.symm_apply_apply a
    conv_lhs => rw [← hsymm]
    change sysL (evL a) j = _; conv_lhs => rw [hu, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]; rfl
  obtain ⟨P, hP_eq⟩ := hP_exists; let W : ℕ → Submodule F L := prefixSpan b₀
  have hW_mono : Monotone W := fun h₁ h₂ hh ↦
    Submodule.span_mono (Set.image_mono fun _ hi ↦ lt_of_lt_of_le hi hh)
  have hW_dim : ∀ h ≤ m, Module.finrank F (W h) = h := fun _ hh ↦ finrank_prefixSpan b₀ hh
  let γ_l : ℕ := if h : l < n then D.colHeight ⟨l, h⟩ else m
  have hγ_l_le : γ_l ≤ m := by
    dsimp only [γ_l]; split_ifs with h
    · exact D.colHeight_le ⟨l, h⟩
    · exact le_rfl
  set R := Finset.univ.filter (fun j : Fin n ↦ l ≤ j.val); set ε := ∑ j ∈ R, (m - D.colHeight j)
  have hcol_γl : ∀ i : Fin l,
      D.colHeight ⟨i.val, lt_of_lt_of_le i.isLt hln⟩ + ε * (l - i.val) ≤ γ_l := by
    intro i; dsimp only [γ_l]; split_ifs with h
    · exact hcol ⟨i.val, lt_of_lt_of_le i.isLt hln⟩ i.isLt h
    · have hR_empty : R = ∅ := Finset.filter_eq_empty_iff.mpr fun j _ hj ↦ by omega
      have hε0 : ε = 0 := by simp [ε, hR_empty]
      rw [hε0, zero_mul, add_zero]; exact D.colHeight_le _
  let ψ : Fin l → (L →ₗ[F] ∀ j : R, L ⧸ W (D.colHeight j.1)) := fun i ↦
    LinearMap.pi fun j ↦ (W (D.colHeight j.1)).mkQ.comp (LinearMap.mulRight F (P i j.1))
  have hfinrank_cod : Module.finrank F (∀ j : R, L ⧸ W (D.colHeight j.1)) = ε := by
    rw [Module.finrank_pi_fintype]
    have hquot : ∀ j : R, Module.finrank F (L ⧸ W (D.colHeight j.1)) = m - D.colHeight j.1 := by
      intro j; have h := Submodule.finrank_quotient_add_finrank (W (D.colHeight j.1))
      rw [hdeg, hW_dim _ (D.colHeight_le j.1)] at h; omega
    simp_rw [hquot]; exact Finset.sum_attach R (fun j ↦ m - D.colHeight j)
  let U : ℕ → Submodule F L := fun i ↦
    W γ_l ⊓ ⨅ k : {k : Fin l // i ≤ k.val}, LinearMap.ker (ψ k.1)
  have hU_mono : Monotone U := fun i₁ i₂ hi ↦ inf_le_inf_left _ (le_iInf fun ⟨k, hk⟩ ↦
    iInf_le (fun k' : {k' : Fin l // i₁ ≤ k'.val} ↦ LinearMap.ker (ψ k'.1)) ⟨k, le_trans hi hk⟩)
  have hU_dim : ∀ d ≤ l, γ_l - ε * d ≤ Module.finrank F (U (l - d)) := by
    intro d; induction d with
    | zero =>
      intro _; have : IsEmpty {k : Fin l // l ≤ k.val} := ⟨fun ⟨k, hk⟩ ↦ not_lt_of_ge hk k.isLt⟩
      have hUl : U l = W γ_l := by dsimp only [U]; rw [iInf_of_empty, inf_top_eq]
      rw [Nat.sub_zero, hUl, hW_dim _ hγ_l_le]; omega
    | succ d ih =>
      intro hd; let idx : Fin l := ⟨l - (d + 1), by omega⟩
      have hU_le : U (l - d) ⊓ LinearMap.ker (ψ idx) ≤ U (l - (d + 1)) :=
        fun _ ⟨⟨hW, hall⟩, hidx⟩ ↦ ⟨hW, (Submodule.mem_iInf _).mpr fun ⟨k, hk⟩ ↦
          if hkeq : k.val = l - (d + 1) then (Fin.ext hkeq : k = idx) ▸ hidx
          else (Submodule.mem_iInf _).mp hall ⟨k, by omega⟩⟩
      have hstep := finrank_le_inf_ker_add (U (l - d)) (ψ idx) ⊤ fun _ _ ↦ Submodule.mem_top
      rw [finrank_top, hfinrank_cod] at hstep
      have hle := Submodule.finrank_mono hU_le; have hih := ih (Nat.le_of_succ_le hd)
      have hmul : ε * (d + 1) = ε * d + ε := Nat.mul_succ ε d; omega
  let Ucol : Fin n → Submodule F L := fun j ↦ if j.val < l then U j.val else W (D.colHeight j)
  have hUcol_mono : Monotone Ucol := by
    intro j₁ j₂ hj; dsimp only [Ucol]; split_ifs with h1 h2 h2
    · exact hU_mono (Fin.le_def.mp hj)
    · have hln_lt : l < n := lt_of_le_of_lt (not_lt.mp h2) j₂.isLt
      have hγ_le : γ_l ≤ D.colHeight j₂ := by
        dsimp only [γ_l]; simp only [hln_lt, ↓reduceDIte]
        exact D.colHeight_mono (Fin.le_def.mpr (not_lt.mp h2))
      exact le_trans inf_le_left (hW_mono hγ_le)
    · have := Fin.le_def.mp hj; omega
    · exact hW_mono (D.colHeight_mono hj)
  have hUcol_dim : ∀ j : Fin n, D.colHeight j ≤ Module.finrank F (Ucol j) := fun j ↦ by
    by_cases hj : j.val < l
    · have hUeq : Ucol j = U j.val := by dsimp only [Ucol]; simp only [hj, ↓reduceIte]
      rw [hUeq]; have h1 := hU_dim (l - j.val) (by omega)
      rw [show l - (l - j.val) = j.val by omega] at h1
      have h2 : D.colHeight j + ε * (l - j.val) ≤ γ_l := hcol_γl ⟨j.val, hj⟩; omega
    · have hUeq : Ucol j = W (D.colHeight j) := by dsimp only [Ucol]; simp only [hj, ↓reduceIte]
      rw [hUeq, hW_dim _ (D.colHeight_le j)]
  obtain ⟨b, hb_le⟩ :=
    exists_basis_prefix_fin hdeg D.colHeight Ucol D.colHeight_le hUcol_mono hUcol_dim
  refine mkOptimalFDRMC_basis D hδ hδn le_rfl b σ
    (fun x hx ↦ (hfix x).mp hx) α hα ⊤ (fun _ _ _ _ ↦ Submodule.mem_top)
    (fun _ _ ↦ Submodule.mem_top) (fun _ ↦ Submodule.mem_top) (fun i ↦ D.colHeight_le _)
    (fun _ _ _ ↦ Submodule.mem_top) (fun j hj a hu ↦ ?_)
  have hjR : j ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  have hb_right : prefixSpan b (D.colHeight j) = W (D.colHeight j) := by
    have hnot : ¬ j.val < l := not_lt.mpr hj
    have h1 := hb_le j; dsimp only [Ucol] at h1; simp only [hnot, ↓reduceIte] at h1
    exact Submodule.eq_of_le_of_finrank_eq h1
      ((finrank_prefixSpan b (D.colHeight_le j)).trans (hW_dim _ (D.colHeight_le j)).symm)
  rw [hb_right, hP_eq (fun k ↦ (a k).1) j]; refine Submodule.sum_mem _ fun i _ ↦ ?_
  have h1 := hb_le ⟨i.val, lt_of_lt_of_le i.isLt hln⟩
  dsimp only [Ucol] at h1; simp only [i.isLt, ↓reduceIte] at h1
  have hui : RankMetric.skewPolyEval F σ (fun k ↦ (a k).1) (α_l i) ∈ LinearMap.ker (ψ i) :=
    le_trans h1 (le_trans inf_le_right
      (iInf_le (fun k : {k : Fin l // i.val ≤ k.val} ↦ LinearMap.ker (ψ k.1)) ⟨i, le_rfl⟩)) (hu i)
  exact (Submodule.Quotient.mk_eq_zero _).mp (congr_fun (LinearMap.mem_ker.mp hui) ⟨j, hjR⟩)

/-- **Lemma 2.5 (`\label{firstcons}`, Etzion--Gorla--Raviv--Wachter-Zeh construction)**: let
$\mathcal{F}$ be an $m \times n$ Ferrers diagram with $m \ge n$ and $1 \le \delta \le n$ such that
each of the rightmost $\delta - 1$ columns has at least $n$ dots. Then there exists an optimal
$[\mathcal{F}, \sum_{i < n - \delta + 1} \gamma_i, \delta]_q$ FDRMC over any finite field $F$. -/
theorem exists_isOptimalFDRMC_of_colHeight_ge (F : Type*) [Field F] [Finite F] {m n : ℕ}
    (D : RectFerrersDiagram m n) (hmn : n ≤ m) {δ : ℕ} (hδ : 1 ≤ δ) (hδn : δ ≤ n)
    (hcol : ∀ j : Fin n, n - (δ - 1) ≤ j.val → n ≤ D.colHeight j) :
    ∃ C : Submodule F (Matrix (Fin m) (Fin n) F), IsOptimalFDRMC F D δ C ∧
      IsFDRMC F D
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - (δ - 1)), D.colHeight j) δ C := by
  let m' := max n (D.colHeight ⟨n - (δ - 1) - 1, by omega⟩)
  obtain ⟨L, _, _, _, _, hdeg, σ, _, hfix⟩ := exists_fieldExt F (by omega : 1 ≤ m')
  let b : Module.Basis (Fin m') F L :=
    (Module.finBasis F L).reindex (Fintype.equivOfCardEq (by simp [hdeg]))
  let ι_n : Fin n ↪ Fin m' :=
    ⟨fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt (le_max_left _ _)⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h)⟩
  refine mkOptimalFDRMC_basis D hδ hδn (max_le hmn (D.colHeight_le _)) b σ
    (fun x hx ↦ (hfix x).mp hx) (b ∘ ι_n) (b.linearIndependent.comp ι_n ι_n.injective) ⊤
    (fun _ _ _ _ ↦ Submodule.mem_top) (fun _ _ ↦ Submodule.mem_top) (fun _ ↦ Submodule.mem_top)
    (fun i ↦ le_trans (D.colHeight_mono (Fin.le_def.mpr (by dsimp; omega))) (le_max_right n _))
    (fun _ _ _ ↦ Submodule.mem_top) (fun j hj _ _ ↦ ?_)
  rw [mem_prefixSpan_iff_equivFun_eq_zero]; intro i hi
  have hm'_le : m' ≤ D.colHeight j :=
    max_le (hcol j hj) (D.colHeight_mono (Fin.le_def.mpr (by dsimp; omega)))
  have := i.isLt; omega

/-- Existence of $[m \times n, \delta]_q$ linear maximum rank-distance (MRD) codes over any finite
field $F$ for $1 \le \delta \le \min(m, n)$. -/
theorem exists_isLinearMRDCode (F : Type*) [Field F] [Finite F] (m n δ : ℕ)
    (hδ : 1 ≤ δ) (hmn : δ ≤ min m n) :
    ∃ C : Submodule F (Matrix (Fin m) (Fin n) F), IsLinearMRDCode F δ C := by
  have hle_T : ∀ {M N : ℕ}, 1 ≤ δ → δ ≤ N → N ≤ M →
      ∃ C : Submodule F (Matrix (Fin M) (Fin N) F), IsLinearMRDCode F δ C := by
    intro M N hδ1 hδN hNM
    let D : RectFerrersDiagram M N := ⟨fun _ ↦ M, fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩
    obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F D hNM hδ1 hδN fun _ _ ↦ hNM
    rw [isFDRMC_iff] at hC; refine ⟨C, ?_⟩
    rw [isLinearMRDCode_iff, mrdBound_of_ge hNM hδ1]; refine ⟨?_, hC.2.2⟩
    have hcard : (Finset.univ.filter (fun j : Fin N ↦ j.val < N - (δ - 1))).card = N + 1 - δ := by
      simpa [show N - (δ - 1) = N + 1 - δ by omega] using
        card_filter_Ico (n := N) (a := 0) (b := N - (δ - 1)) (by omega)
    rw [hC.2.1]; change ∑ _j ∈ _, M = M * (N + 1 - δ)
    rw [Finset.sum_const, hcard, smul_eq_mul, mul_comm]
  by_cases hnm : n ≤ m
  · exact hle_T hδ (le_trans hmn (min_le_right m n)) hnm
  · obtain ⟨C, hC⟩ := hle_T hδ (le_trans hmn (min_le_left m n)) (by omega : m ≤ n)
    let eT := Matrix.transposeLinearEquiv (Fin n) (Fin m) F F
    refine ⟨C.map eT.toLinearMap, ?_⟩; rw [isLinearMRDCode_iff] at hC ⊢
    refine ⟨by rw [LinearEquiv.finrank_map_eq, hC.1, mrdBound_pos hδ, mrdBound_pos hδ,
      max_comm, min_comm], ?_⟩
    rintro _ ⟨A, hAC, rfl⟩ hne; change δ ≤ Aᵀ.rank; rw [Matrix.rank_transpose]
    exact hC.2 A hAC (fun h0 ↦ hne (by simp [h0]))

/-! ### 4. Lemma 2.7 (`\label{gecons}`, Zhang--Ge Subfield-Chain Construction) -/

/-- **Lemma 2.7 (`\label{gecons}`, Zhang--Ge subfield-chain construction)**: let
$1 = t_0 < t_1 < \dots < t_r \le m$ satisfy $t_1 \mid t_2 \mid \dots \mid t_r$,
$t_{r-1} < n \le t_r$, and $n - t_1 + 1 < \delta \le n$. If
$\mathcal{F} = [\gamma_1, \dots, \gamma_n]$ is an $m \times n$ Ferrers diagram with
$\gamma_{n-\delta} \le t_1$, $\gamma_{n-\delta+1} \ge t_1$, and $\gamma_{t_i} \ge t_{i+1}$ for
$1 \le i < r$ (in 0-indexed coordinates), then there exists an optimal
$[\mathcal{F}, \sum_{j < n - \delta + 1} \gamma_i, \delta]_q$ FDRMC over any finite field $F$. -/
theorem exists_isOptimalFDRMC_of_dvd_chain (F : Type*) [Field F] [Finite F] {m n δ r : ℕ}
    (D : RectFerrersDiagram m n) (hr : 1 ≤ r) (t : ℕ → ℕ) (ht0 : t 0 = 1)
    (ht_mono : ∀ i < r, t i < t (i + 1)) (htr : t r ≤ m)
    (hdvd : ∀ i, 1 ≤ i → i < r → t i ∣ t (i + 1)) (hn_gt : t (r - 1) < n) (hn_le : n ≤ t r)
    (hδ_gt : n - t 1 + 1 < δ) (hδ_le : δ ≤ n)
    (hγ_le : ∀ h : n - δ < n, D.colHeight ⟨n - δ, h⟩ ≤ t 1)
    (hγ_ge : ∀ h : n - δ + 1 < n, t 1 ≤ D.colHeight ⟨n - δ + 1, h⟩)
    (hγ_step : ∀ i, 1 ≤ i → i < r → ∀ h : t i < n, t (i + 1) ≤ D.colHeight ⟨t i, h⟩) :
    ∃ C : Submodule F (Matrix (Fin m) (Fin n) F), IsOptimalFDRMC F D δ C ∧
      IsFDRMC F D
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - (δ - 1)), D.colHeight j) δ C := by
  classical
  have ht_le : ∀ i j, i ≤ j → j ≤ r → t i ≤ t j := fun i j hij hjr ↦ by
    induction j with
    | zero => obtain rfl : i = 0 := (by omega); exact le_rfl
    | succ j ih =>
      by_cases hij' : i ≤ j
      · exact (ih hij' (by omega)).trans (ht_mono j (by omega)).le
      · obtain rfl : i = j + 1 := (by omega); exact le_rfl
  have ht_pos : ∀ i ≤ r, 1 ≤ t i := fun i hi ↦ ht0 ▸ ht_le 0 i (Nat.zero_le i) hi
  have htr_pos : 1 ≤ t r := le_trans (ht_pos (r - 1) (by omega)) (le_trans (le_of_lt hn_gt) hn_le)
  have ht_dvd : ∀ i j, i ≤ j → j ≤ r → t i ∣ t j := fun i j hij hjr ↦ by
    induction j with
    | zero => obtain rfl : i = 0 := (by omega); exact dvd_rfl
    | succ j ih =>
      by_cases hij' : i ≤ j
      · refine dvd_trans (ih hij' (by omega)) ?_
        rcases eq_or_ne j 0 with rfl | hj0
        · rw [ht0]; exact one_dvd _
        · exact hdvd j (by omega) (by omega)
      · obtain rfl : i = j + 1 := (by omega); exact dvd_rfl
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨L, _, _, _, _, hdeg, σ, hσ_apply, hfix⟩ := exists_fieldExt F htr_pos
  have : Finite L := Finite.of_fintype L
  let E_sub : ℕ → IntermediateField F L := fun i ↦ IntermediateField.frobeniusPow F L (t i)
  have hE_le : ∀ i j, i ≤ j → j ≤ r → (E_sub i).toSubmodule ≤ (E_sub j).toSubmodule :=
    fun i j hij hjr ↦ IntermediateField.frobeniusPow_le_of_dvd (ht_dvd i j hij hjr)
  have hE_dim : ∀ i ≤ r, Module.finrank F (E_sub i).toSubmodule = t i := fun i hi ↦
    IntermediateField.finrank_frobeniusPow_of_dvd (hdeg ▸ ht_dvd i r hi le_rfl)
  have hE_mul : ∀ i, ∀ x ∈ (E_sub i).toSubmodule, ∀ y ∈ (E_sub i).toSubmodule,
      x * y ∈ (E_sub i).toSubmodule := fun i _ hx _ hy ↦ (E_sub i).mul_mem hx hy
  have hE_σ : ∀ i, ∀ x ∈ (E_sub i).toSubmodule, σ x ∈ (E_sub i).toSubmodule := by
    intro i x hx; change σ x ∈ E_sub i; change x ∈ E_sub i at hx
    rw [IntermediateField.mem_frobeniusPow] at hx ⊢; rw [hσ_apply, ← pow_mul, mul_comm, pow_mul, hx]
  have hE_σpow : ∀ i m_pow, ∀ x ∈ (E_sub i).toSubmodule, (σ ^ m_pow) x ∈ (E_sub i).toSubmodule := by
    intro i m_pow; induction m_pow with
    | zero => intro x hx; simpa using hx
    | succ m_pow ih => intro x hx; rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (hE_σ i x hx)
  obtain ⟨b, hb_le⟩ := exists_basis_prefix_fin hdeg (fun i : Fin (r + 1) ↦ t i.val)
    (fun i : Fin (r + 1) ↦ (E_sub i.val).toSubmodule)
    (fun i ↦ ht_le i.val r (Nat.lt_succ_iff.mp i.isLt) le_rfl)
    (fun i j hij ↦ hE_le i.val j.val (Fin.le_def.mp hij) (Nat.lt_succ_iff.mp j.isLt))
    (fun i ↦ (hE_dim i.val (Nat.lt_succ_iff.mp i.isLt)).ge)
  have hb_eq : ∀ i ≤ r, prefixSpan b (t i) = (E_sub i).toSubmodule := fun i hi ↦
    Submodule.eq_of_le_of_finrank_eq (hb_le ⟨i, Nat.lt_succ_of_le hi⟩)
      ((finrank_prefixSpan b (ht_le i r hi le_rfl)).trans (hE_dim i hi).symm)
  have hγ_le_t1 : ∀ i : Fin (n - (δ - 1)), D.colHeight ⟨i.val, by omega⟩ ≤ t 1 := fun i ↦
    le_trans (D.colHeight_mono (Fin.le_def.mpr (by dsimp; omega))) (hγ_le (by omega))
  let ι_n : Fin n ↪ Fin (t r) :=
    ⟨fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hn_le⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h)⟩
  refine mkOptimalFDRMC_basis D (by omega) hδ_le htr b σ
    (fun x hx ↦ (hfix x).mp hx) (b ∘ ι_n) (b.linearIndependent.comp ι_n ι_n.injective)
    (E_sub 1).toSubmodule (hE_mul 1) (hE_σ 1)
    (fun i ↦ by
      rw [← hb_eq 1 hr]; have := i.isLt
      exact Submodule.subset_span ⟨⟨i.val, by omega⟩, by dsimp; omega, rfl⟩)
    (fun i ↦ le_trans (hγ_le_t1 i) (ht_le 1 r hr le_rfl))
    (fun i ↦ by
      rw [← hb_eq 1 hr]
      exact Submodule.span_mono (Set.image_mono fun _ hk ↦ lt_of_lt_of_le hk (hγ_le_t1 i)))
    (fun j hj a _ ↦ ?_)
  let S := Finset.univ.filter (fun i : Fin r ↦ t i.val ≤ j.val)
  have hS : S.Nonempty := ⟨⟨0, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
  let i₀ := S.max' hS
  have hi₀_le : t i₀.val ≤ j.val := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hj_lt_succ : j.val < t (i₀.val + 1) := by
    by_cases hsucc : i₀.val + 1 < r
    · by_contra hge
      have hle := Fin.le_def.mp (Finset.le_max' S ⟨i₀.val + 1, hsucc⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩))
      dsimp at hle; omega
    · rw [show i₀.val + 1 = r by omega]; exact lt_of_lt_of_le j.isLt hn_le
  have hα_j : b ⟨j.val, lt_of_lt_of_le j.isLt hn_le⟩ ∈ (E_sub (i₀.val + 1)).toSubmodule := by
    rw [← hb_eq (i₀.val + 1) (by omega)]
    exact Submodule.subset_span ⟨⟨j.val, lt_of_lt_of_le j.isLt hn_le⟩, hj_lt_succ, rfl⟩
  have hw_mem : RankMetric.skewPolyEval F σ (fun k ↦ (a k).1)
      (b ⟨j.val, lt_of_lt_of_le j.isLt hn_le⟩) ∈ prefixSpan b (t (i₀.val + 1)) := by
    rw [hb_eq (i₀.val + 1) (by omega), RankMetric.skewPolyEval_apply]
    exact Submodule.sum_mem _ fun k _ ↦
      hE_mul (i₀.val + 1) _ (hE_le 1 (i₀.val + 1) (by omega) (by omega) (a k).2) _
        (hE_σpow (i₀.val + 1) k.val _ hα_j)
  have hstep_le : t (i₀.val + 1) ≤ D.colHeight j := by
    rcases Nat.eq_zero_or_pos i₀.val with h0 | hpos
    · rw [h0]; have := j.isLt
      exact le_trans (hγ_ge (by omega)) (D.colHeight_mono (Fin.le_def.mpr (by dsimp; omega)))
    · exact le_trans (hγ_step i₀.val hpos i₀.isLt (lt_of_le_of_lt hi₀_le j.isLt))
        (D.colHeight_mono (Fin.le_def.mpr hi₀_le))
  exact Submodule.span_mono (Set.image_mono fun _ hk ↦ lt_of_lt_of_le hk hstep_le) hw_mem

/-! ### 5. Lemma 2.8 (`\label{ratlem}`, Pratihar--Randrianarisoa--Polak Block-Step Construction) -/

lemma finSigmaFinEquiv_lt_of_fst_lt {p : ℕ} {μ : Fin p → ℕ}
    (x y : (s : Fin p) × Fin (μ s)) (h : x.1 < y.1) :
    finSigmaFinEquiv x < finSigmaFinEquiv y := by
  rw [Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  have hsum : ∀ s : Fin p, ∑ i : Fin s.val, μ (Fin.castLE s.isLt.le i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i < s), μ i := fun s ↦
    Finset.sum_bij (fun (i : Fin s.val) _ ↦ Fin.castLE s.isLt.le i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h))
      (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum x.1, hsum y.1]
  have hsub : Insert.insert x.1 (Finset.univ.filter (fun i : Fin p ↦ i < x.1)) ⊆
      Finset.univ.filter (fun i : Fin p ↦ i < y.1) := fun i hi ↦ by
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hi').2 h⟩
  have hle : ∑ i ∈ Insert.insert x.1 (Finset.univ.filter (fun i : Fin p ↦ i < x.1)), μ i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i < y.1), μ i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  rw [Finset.sum_insert (by simp)] at hle; have := x.2.isLt; omega

lemma finSigmaFinEquiv_symm_fst_mono {p : ℕ} {μ : Fin p → ℕ} :
    Monotone (fun j : Fin (∑ s : Fin p, μ s) ↦ (finSigmaFinEquiv.symm j).1) := by
  intro i j hij; by_contra hlt
  have h := finSigmaFinEquiv_lt_of_fst_lt _ _ (not_le.mp hlt)
  simp only [Equiv.apply_symm_apply] at h; exact not_lt_of_ge hij h

/-- The $m \times n$ block-step Ferrers diagram of Lemma 2.8, with $p \ge 1$
column blocks of widths $\mu_0, \dots, \mu_{p-1}$ and column heights $r_s = k_s \cdot \mu_{\max}$
where $\mu_{\max} = \sup_s \mu_s$, $m = k_{p-1} \cdot \mu_{\max}$, and $n = \sum_s \mu_s$. -/
def blockMultiplesDiagram {p : ℕ} (hp : 1 ≤ p) (μ k : Fin p → ℕ) (hk_mono : StrictMono k) :
    RectFerrersDiagram (k ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ * Finset.univ.sup μ)
      (∑ s : Fin p, μ s) where
  colHeight j := k (finSigmaFinEquiv.symm j).1 * Finset.univ.sup μ
  colHeight_le j := Nat.mul_le_mul_right _
    (hk_mono.monotone (Fin.le_def.mpr (by dsimp; have := (finSigmaFinEquiv.symm j).1.isLt; omega)))
  colHeight_mono _ _ hij := Nat.mul_le_mul_right _
    (hk_mono.monotone (finSigmaFinEquiv_symm_fst_mono hij))

/-- **Lemma 2.8 (`\label{ratlem}`, Pratihar--Randrianarisoa--Polak construction)**: let
$(\mu_0, \dots, \mu_{p-1})$ be positive integers ($p \ge 1$), $\mu_{\max} = \sup_s \mu_s$, and
$0 < k_0 < \dots < k_{p-1} < |F|$. Then for the $m \times n$ Ferrers diagram
$\mathcal{F} = \text{blockMultiplesDiagram } hp \, \mu \, k \, hk\_mono$ and any
$1 \le d \le n = \sum_s \mu_s$, there exists an optimal
$[\mathcal{F}, \sum_{j < n - d + 1} \gamma_j, d]_q$ FDRMC over $F$. -/
theorem exists_isOptimalFDRMC_block_multiples (F : Type*) [Field F] [Fintype F] {p : ℕ} (hp : 1 ≤ p)
    (μ k : Fin p → ℕ) (hμ_pos : ∀ s : Fin p, 1 ≤ μ s) (hk_pos : ∀ s : Fin p, 1 ≤ k s)
    (hk_mono : StrictMono k) (hk_lt : k ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ < Fintype.card F)
    {d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ ∑ s : Fin p, μ s) :
    ∃ C : Submodule F
        (Matrix (Fin (k ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩ * Finset.univ.sup μ))
          (Fin (∑ s : Fin p, μ s)) F),
      IsOptimalFDRMC F (blockMultiplesDiagram hp μ k hk_mono) d C ∧
      IsFDRMC F (blockMultiplesDiagram hp μ k hk_mono)
        (∑ j ∈ Finset.univ.filter (fun j : Fin (∑ s : Fin p, μ s) ↦
          j.val < (∑ s : Fin p, μ s) - (d - 1)),
          (blockMultiplesDiagram hp μ k hk_mono).colHeight j) d C := by
  classical
  set μ_max := Finset.univ.sup μ; set K := k ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩
  set n := ∑ s : Fin p, μ s; set l := n - (d - 1); set D := blockMultiplesDiagram hp μ k hk_mono
  have hμ_le : ∀ s : Fin p, μ s ≤ μ_max := fun s ↦ Finset.le_sup (Finset.mem_univ s)
  have hμ_max_pos : 1 ≤ μ_max := le_trans (hμ_pos ⟨0, hp⟩) (hμ_le ⟨0, hp⟩)
  have hk_le_K : ∀ s : Fin p, k s ≤ K := fun s ↦
    hk_mono.monotone (Fin.le_def.mpr (by dsimp; have := s.isLt; omega))
  have hval_lt_k : ∀ s : Fin p, s.val < k s := by
    rintro ⟨s, hs⟩; induction s with
    | zero => exact hk_pos ⟨0, hs⟩
    | succ s ih =>
      have h1 := ih (Nat.lt_of_succ_lt hs)
      have h2 : k ⟨s, Nat.lt_of_succ_lt hs⟩ < k ⟨s + 1, hs⟩ :=
        hk_mono (Fin.lt_def.mpr (Nat.lt_succ_self s))
      dsimp at h1 ⊢; omega
  have hp_le_K : p ≤ K := by
    have h := hval_lt_k ⟨p - 1, Nat.sub_lt hp Nat.zero_lt_one⟩; dsimp at h; omega
  obtain ⟨L, _, _, _, _, hdeg, σ, _, hfix⟩ := exists_fieldExt F hμ_max_pos
  have : Finite L := Finite.of_fintype L
  let b : Module.Basis (Fin μ_max) F L :=
    (Module.finBasis F L).reindex (Fintype.equivOfCardEq (by simp [hdeg]))
  let M := (Nat.card L - 1) / (Nat.card F - 1)
  have hpow_norm : ∀ x : L, x ^ M = algebraMap F L (Algebra.norm F x) :=
    fun _ ↦ FiniteField.algebraMap_norm_eq_pow.symm
  have hσ_pow : ∀ x : L, x ≠ 0 → (σ x) ^ M = x ^ M := fun x _ ↦ by
    rw [← map_pow, (hfix (x ^ M)).mpr ⟨Algebra.norm F x, (hpow_norm x).symm⟩]
  have hp_units : p ≤ Fintype.card Fˣ := by rw [Fintype.card_units]; omega
  let eu : Fin (Fintype.card Fˣ) ≃ Fˣ := (Fintype.equivFin Fˣ).symm
  let c : Fin p → F := fun s ↦ (eu ⟨s.val, lt_of_lt_of_le s.isLt hp_units⟩ : F)
  have hc_ne : ∀ s : Fin p, c s ≠ 0 := fun _ ↦ Units.ne_zero _
  have hc_inj : Function.Injective c := fun _ _ h ↦
    Fin.ext (Fin.mk.inj_iff.mp (eu.injective (Units.ext h)))
  choose γ hγ_norm using fun s : Fin p ↦ FiniteField.norm_surjective F L (c s)
  have hγ_ne : ∀ s : Fin p, γ s ≠ 0 := fun s h0 ↦
    hc_ne s (by rw [← hγ_norm s, h0, Algebra.norm_zero])
  have hγ_inj : ∀ s₁ s₂ : Fin p, (γ s₁) ^ M = (γ s₂) ^ M → s₁ = s₂ := fun s₁ s₂ h ↦ by
    rw [hpow_norm, hpow_norm, hγ_norm, hγ_norm] at h; exact hc_inj ((algebraMap F L).injective h)
  let blk : Fin n → Fin p := fun j ↦ (finSigmaFinEquiv.symm j).1
  have hblk_mono : Monotone (fun j : Fin n ↦ k (blk j)) :=
    hk_mono.monotone.comp finSigmaFinEquiv_symm_fst_mono
  let S_l : Fin K → Finset (Fin n) := fun v ↦
    Finset.univ.filter (fun j : Fin n ↦ j.val < l ∧ v.val < k (blk j))
  let m_v : Fin K → ℕ := fun v ↦ (S_l v).card; let V := ∀ v : Fin K, Fin (m_v v) → L
  have hV_dim : Module.finrank F V =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < l), D.colHeight j := by
    rw [Module.finrank_pi_fintype]
    have h1 : ∀ v : Fin K, Module.finrank F (Fin (m_v v) → L) = m_v v * μ_max := fun v ↦ by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, hdeg]
    simp_rw [h1, ← Finset.sum_mul]
    have hsum_mv : ∑ v : Fin K, m_v v =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < l), k (blk j) := by
      have hcard_eq : ∀ v : Fin K, m_v v = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < l),
          if v.val < k (blk j) then 1 else 0 := fun v ↦ by
        simp only [m_v, S_l, ← Finset.card_filter, Finset.filter_filter]
      simp_rw [hcard_eq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.card_filter]
      simpa using card_filter_Ico (n := K) (a := 0) (b := k (blk j)) (hk_le_K (blk j))
    rw [hsum_mv, Finset.sum_mul]; rfl
  let evalBlock : V → ℕ → (s : Fin p) → Fin (μ s) → L := fun a u s t ↦
    if u < k s then twistedEval σ (γ s)
      (a ⟨k s - 1 - u, by have := hk_pos s; have := hk_le_K s; omega⟩)
      (b ⟨t.val, lt_of_lt_of_le t.isLt (hμ_le s)⟩)
    else 0
  let valL : V → ℕ → Fin n → L := fun a u j ↦
    evalBlock a u (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2
  have hvalL_sigma : ∀ (a : V) (u : ℕ) (s : Fin p) (t : Fin (μ s)),
      valL a u (finSigmaFinEquiv ⟨s, t⟩) = evalBlock a u s t := fun a u s t ↦
    congrArg (fun q : (s : Fin p) × Fin (μ s) ↦ evalBlock a u q.1 q.2)
      (finSigmaFinEquiv.symm_apply_apply ⟨s, t⟩)
  have hvalL_add : ∀ (a₁ a₂ : V) (u : ℕ) (j : Fin n),
      valL (a₁ + a₂) u j = valL a₁ u j + valL a₂ u j := fun a₁ a₂ u j ↦ by
    dsimp only [valL, evalBlock]; split_ifs with h
    · simp only [twistedEval_apply]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ add_mul (a₁ _ i) (a₂ _ i) _
    · exact (add_zero 0).symm
  have hvalL_smul : ∀ (c : F) (a : V) (u : ℕ) (j : Fin n),
      valL (c • a) u j = c • valL a u j := fun c a u j ↦ by
    dsimp only [valL, evalBlock]; split_ifs with h
    · simp only [twistedEval_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_mul_assoc c (a _ i) _
    · exact (smul_zero c).symm
  let Φ : V →ₗ[F] Matrix (Fin (K * μ_max)) (Fin n) F :=
    { toFun := fun a i j ↦
        b.equivFun (valL a (i.val / μ_max) j) ⟨i.val % μ_max, Nat.mod_lt _ hμ_max_pos⟩
      map_add' := fun a₁ a₂ ↦ by
        ext i j; change b.equivFun (valL (a₁ + a₂) (i.val / μ_max) j) _ =
          b.equivFun (valL a₁ (i.val / μ_max) j) _ + b.equivFun (valL a₂ (i.val / μ_max) j) _
        rw [hvalL_add, map_add, Pi.add_apply]
      map_smul' := fun c a ↦ by
        ext i j; change b.equivFun (valL (c • a) (i.val / μ_max) j) _ =
          c * b.equivFun (valL a (i.val / μ_max) j) _
        rw [hvalL_smul, map_smul, Pi.smul_apply, smul_eq_mul] }
  refine mkOptimalFDRMC D hd1 Φ (fun a ↦ ?_) (fun a ha ↦ ?_) hV_dim
  · rw [RectFerrersDiagram.mem_matrixSpace_iff]; intro i j hij
    have hu : ¬ i.val / μ_max < k (finSigmaFinEquiv.symm j).1 :=
      not_lt.mpr ((Nat.le_div_iff_mul_le hμ_max_pos).mpr hij)
    change b.equivFun (valL a (i.val / μ_max) j) _ = 0
    dsimp only [valL, evalBlock]; simp only [hu, ↓reduceIte, map_zero, Pi.zero_apply]
  · obtain ⟨v_witness, hv_witness⟩ : ∃ v : Fin K, a v ≠ 0 := by
      by_contra hall; push Not at hall; exact ha (funext hall)
    let S_act := Finset.univ.filter (fun v : Fin K ↦ a v ≠ 0)
    have hS_act : S_act.Nonempty :=
      ⟨v_witness, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_witness⟩⟩
    let v₀ := S_act.max' hS_act
    have hv₀_ne : a v₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_act hS_act)).2
    have hv₀_max : ∀ v : Fin K, v₀ < v → a v = 0 := fun v hv ↦ by
      by_contra hne
      exact not_lt_of_ge
        (Finset.le_max' S_act v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩)) hv
    have hmv₀_pos : 1 ≤ m_v v₀ := by
      by_contra h0; have hm0 : m_v v₀ = 0 := by omega
      exact hv₀_ne (funext fun i ↦ (Nat.not_lt_zero i.val (hm0 ▸ i.isLt)).elim)
    let zMap : (Fin n → F) →ₗ[F] (Fin p → L) :=
      { toFun := fun x s ↦ ∑ t : Fin (μ s),
          x (finSigmaFinEquiv ⟨s, t⟩) • b ⟨t.val, lt_of_lt_of_le t.isLt (hμ_le s)⟩
        map_add' := fun x y ↦ by ext s; simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by ext s; simp [Finset.smul_sum, mul_smul] }
    have hzMap_mem : ∀ (x : Fin n → F) (s : Fin p), zMap x s ∈ prefixSpan b (μ s) := fun x s ↦ by
      change ∑ t : Fin (μ s), _ ∈ _
      exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨t.val, lt_of_lt_of_le t.isLt (hμ_le s)⟩, t.isLt, rfl⟩)
    have hzMap_inj : Function.Injective zMap := injective_of_map_eq_zero zMap fun x hx ↦ by
      ext j; obtain ⟨⟨s, t⟩, rfl⟩ := finSigmaFinEquiv.surjective j
      have hs0 : zMap x s = 0 := congr_fun hx s
      let ι_s : Fin (μ s) ↪ Fin μ_max :=
        ⟨fun t' ↦ ⟨t'.val, lt_of_lt_of_le t'.isLt (hμ_le s)⟩,
          fun _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h)⟩
      exact Fintype.linearIndependent_iff.mp (b.linearIndependent.comp ι_s ι_s.injective)
        (fun t' ↦ x (finSigmaFinEquiv ⟨s, t'⟩)) hs0 t
    have hrow_eq : ∀ x ∈ LinearMap.ker (Φ a).mulVecLin, ∀ u < K, ∑ s : Fin p,
        (if u < k s then twistedEval σ (γ s)
          (a ⟨k s - 1 - u, by have := hk_pos s; have := hk_le_K s; omega⟩) (zMap x s)
        else 0) = 0 := by
      intro x hx u hu
      have hsum_j : ∑ j : Fin n, x j • valL a u j = 0 := by
        apply b.equivFun.injective; ext r
        let i : Fin (K * μ_max) := ⟨u * μ_max + r.val, by
          calc u * μ_max + r.val < u * μ_max + μ_max := Nat.add_lt_add_left r.isLt _
            _ = (u + 1) * μ_max := by ring
            _ ≤ K * μ_max := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hu)⟩
        have hdiv : i.val / μ_max = u := by
          dsimp [i]
          rw [mul_comm u μ_max, Nat.mul_add_div hμ_max_pos, Nat.div_eq_of_lt r.isLt, add_zero]
        have hmod : (⟨i.val % μ_max, Nat.mod_lt _ hμ_max_pos⟩ : Fin μ_max) = r :=
          Fin.ext (by dsimp [i]; rw [mul_comm u μ_max, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt])
        have hxi := congr_fun (LinearMap.mem_ker.mp hx) i
        change ∑ j : Fin n,
          b.equivFun (valL a (i.val / μ_max) j) ⟨i.val % μ_max, Nat.mod_lt _ hμ_max_pos⟩ * x j = 0
          at hxi
        rw [hdiv, hmod] at hxi
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_zero,
          Pi.zero_apply]
        simpa [mul_comm] using hxi
      rw [← Equiv.sum_comp finSigmaFinEquiv (fun j ↦ x j • valL a u j), Fintype.sum_sigma] at hsum_j
      refine Eq.trans (Finset.sum_congr rfl fun s _ ↦ ?_) hsum_j
      by_cases h : u < k s
      · simp only [h, ↓reduceIte, zMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
          hvalL_sigma, evalBlock]
      · simp only [h, ↓reduceIte, hvalL_sigma, evalBlock, smul_zero, Finset.sum_const_zero]
    let k' := m_v v₀ - 1
    have hk' : k' + 1 = m_v v₀ := by omega
    let a₀ : Fin (k' + 1) → L := a v₀ ∘ Fin.cast hk'
    have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ hv₀_ne (funext fun i ↦ congr_fun h0 (Fin.cast hk'.symm i))
    have ha₀_eq : ∀ (s : Fin p) (z : L),
        twistedEval σ (γ s) (a v₀) z = twistedEval σ (γ s) a₀ z := fun s z ↦ by
      simp only [twistedEval_apply, a₀]
      exact (Equiv.sum_comp (Fin.castOrderIso hk').toEquiv
        (fun i : Fin (m_v v₀) ↦ a v₀ i * (twistedFrob σ (γ s) ^ i.val) z)).symm
    let T : Fin p → Submodule F L := fun s ↦
      if v₀.val < k s then LinearMap.ker (twistedEval σ (γ s) a₀) else prefixSpan b (μ s)
    have hker_sum : Module.finrank F (LinearMap.ker (Φ a).mulVecLin) ≤
        ∑ s : Fin p, Module.finrank F (T s) :=
      finrank_le_sum_ker (LinearMap.ker (Φ a).mulVecLin)
        (fun s ↦ (LinearMap.proj s).comp zMap) T
        (fun x _ hx ↦ hzMap_inj ((funext hx).trans (map_zero zMap).symm))
        (fun sr x hx_ker hzs ↦ by
          dsimp only [T, LinearMap.comp_apply, LinearMap.proj_apply]
          split_ifs with hvk
          · rw [LinearMap.mem_ker, ← ha₀_eq]; let u₀ := k sr - 1 - v₀.val
            have hu₀_lt : u₀ < k sr := by omega
            have hrow := hrow_eq x hx_ker u₀ (lt_of_lt_of_le hu₀_lt (hk_le_K sr))
            rw [Finset.sum_eq_single sr] at hrow
            · simp only [hu₀_lt, ↓reduceIte] at hrow
              have hv_eq :
                  (⟨k sr - 1 - u₀, by have := hk_pos sr; have := hk_le_K sr; omega⟩ : Fin K) = v₀ :=
                Fin.ext (by dsimp [u₀]; omega)
              rwa [hv_eq] at hrow
            · intro s _ hne; rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hzs0 : zMap x s = 0 := hzs s hlt; split_ifs <;> simp [hzs0]
              · have hks : k sr < k s := hk_mono hgt; split_ifs with hus
                · have hv_gt : v₀ < ⟨k s - 1 - u₀, by have := hk_pos s; have := hk_le_K s; omega⟩ :=
                    Fin.lt_def.mpr (by dsimp [u₀]; omega)
                  rw [hv₀_max _ hv_gt]; simp [twistedEval_apply]
                · rfl
            · intro h; exact (h (Finset.mem_univ sr)).elim
          · exact hzMap_mem x sr)
    have hsplit_sum : ∑ s : Fin p, Module.finrank F (T s) ≤
        (∑ s : Fin p, Module.finrank F (LinearMap.ker (twistedEval σ (γ s) a₀))) +
          ∑ s : Fin p, (if k s ≤ v₀.val then μ s else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun s _ ↦ ?_
      by_cases hvk : v₀.val < k s
      · have hTeq : T s = LinearMap.ker (twistedEval σ (γ s) a₀) := by
          dsimp only [T]; simp only [hvk, ↓reduceIte]
        rw [hTeq]; split_ifs <;> omega
      · have hTeq : T s = prefixSpan b (μ s) := by dsimp only [T]; simp only [hvk, ↓reduceIte]
        rw [hTeq, finrank_prefixSpan b (hμ_le s)]; split_ifs <;> omega
    have htwisted := sum_finrank_ker_twistedEval_le σ
      (fun x hx ↦ (hfix x).mp hx) hσ_pow γ hγ_ne hγ_inj a₀ ha₀_ne
    have hlow_sum : m_v v₀ + ∑ s : Fin p, (if k s ≤ v₀.val then μ s else 0) = l := by
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by change 0 < m_v v₀; omega)
      rcases (Finset.mem_filter.mp hj₀).2 with ⟨hj₀_l, hj₀_k⟩
      let S_low := Finset.univ.filter (fun j : Fin n ↦ k (blk j) ≤ v₀.val)
      have hlow_lt_l : ∀ j ∈ S_low, j.val < l := fun j hj ↦ by
        have hkj := (Finset.mem_filter.mp hj).2
        have hlt : j < j₀ := by
          by_contra hge
          have hmono : k (blk j₀) ≤ k (blk j) := hblk_mono (not_lt.mp hge); omega
        exact lt_trans hlt hj₀_l
      have hdisj : Disjoint (S_l v₀) S_low := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
        have := (Finset.mem_filter.mp hj₁).2.2; have := (Finset.mem_filter.mp hj₂).2; omega
      have hunion : S_l v₀ ∪ S_low = Finset.univ.filter (fun j : Fin n ↦ j.val < l) := by
        ext j
        simp only [S_l, S_low, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.elim And.left fun hle ↦
            hlow_lt_l j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩),
          fun hjl ↦ (lt_or_ge v₀.val (k (blk j))).imp (fun h ↦ ⟨hjl, h⟩) id⟩
      have hcard_union : m_v v₀ + S_low.card = l := by
        dsimp only [m_v]; rw [← Finset.card_union_of_disjoint hdisj, hunion]
        simpa using card_filter_Ico (n := n) (a := 0) (b := l) (by omega)
      have hcard_low : S_low.card = ∑ s : Fin p, (if k s ≤ v₀.val then μ s else 0) := by
        dsimp only [S_low]
        rw [Finset.card_eq_sum_ones, Finset.sum_filter,
          ← Equiv.sum_comp finSigmaFinEquiv (fun j ↦ if k (blk j) ≤ v₀.val then 1 else 0),
          Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [blk, Equiv.symm_apply_apply]; by_cases hks : k s ≤ v₀.val <;> simp [hks]
      omega
    have hrn := LinearMap.finrank_range_add_finrank_ker (Φ a).mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    have hrank_def : (Φ a).rank = Module.finrank F (LinearMap.range (Φ a).mulVecLin) := rfl; omega

/-! ### 6. Lemma 2.9 (`\label{comcons}`, Block-Diagonal Combination Construction) -/

/-- The combined $(m_2 + m_3) \times (n_1 + n_3)$ Ferrers diagram
$\mathcal{F} = \begin{pmatrix} \mathcal{F}_1 & \mathcal{D} \\ & \mathcal{F}_2 \end{pmatrix}$ of
Lemma 2.9. -/
def combineDiagram {m₁ n₁ m₂ n₂ : ℕ} (D₁ : RectFerrersDiagram m₁ n₁)
    (D₂ : RectFerrersDiagram m₂ n₂) (m₃ n₃ : ℕ) (hm₃ : m₁ ≤ m₃) (hn₃ : n₂ ≤ n₃) :
    RectFerrersDiagram (m₂ + m₃) (n₁ + n₃) where
  colHeight j :=
    if hj₁ : j.val < n₁ then D₁.colHeight ⟨j.val, hj₁⟩
    else if _ : j.val < n₁ + (n₃ - n₂) then m₃
    else m₃ + D₂.colHeight ⟨j.val - (n₁ + (n₃ - n₂)), by have := j.isLt; omega⟩
  colHeight_le j := by
    split_ifs with hj₁ hj₂
    · have := D₁.colHeight_le ⟨j.val, hj₁⟩; omega
    · omega
    · have := D₂.colHeight_le ⟨j.val - (n₁ + (n₃ - n₂)), by have := j.isLt; omega⟩; omega
  colHeight_mono i j hij := by
    have hij_val : i.val ≤ j.val := Fin.le_def.mp hij
    dsimp only; split_ifs with hi₁ hj₁ hj₂ hi₂ hj₁ hj₂ hj₁ hj₂
    · exact D₁.colHeight_mono (Fin.le_def.mpr hij_val)
    · exact (D₁.colHeight_le ⟨i.val, hi₁⟩).trans hm₃
    · exact ((D₁.colHeight_le ⟨i.val, hi₁⟩).trans hm₃).trans (Nat.le_add_right _ _)
    · omega
    · exact le_rfl
    · exact Nat.le_add_right _ _
    · omega
    · omega
    · exact Nat.add_le_add_left (D₂.colHeight_mono (Fin.le_def.mpr (by dsimp; omega))) m₃

/-- Alias for `combineDiagram`. -/
abbrev blockFerrersDiagram {m₁ n₁ m₂ n₂ : ℕ} (D₁ : RectFerrersDiagram m₁ n₁)
    (D₂ : RectFerrersDiagram m₂ n₂) (m₃ n₃ : ℕ) (hm₃ : m₁ ≤ m₃) (hn₃ : n₂ ≤ n₃) :
    RectFerrersDiagram (m₂ + m₃) (n₁ + n₃) :=
  combineDiagram D₁ D₂ m₃ n₃ hm₃ hn₃

/-- **Lemma 2.9**: if there exists an $[\mathcal{F}_1, k, \delta_1]_q$ FDRMC
and an $[\mathcal{F}_2, k, \delta_2]_q$ FDRMC, then there exists an
$[\mathcal{F}, k, \delta_1 + \delta_2]_q$ FDRMC for
$\mathcal{F} = \text{combineDiagram } \mathcal{F}_1 \, \mathcal{F}_2 \, m_3 \, n_3$. -/
theorem exists_isFDRMC_combineDiagram {F : Type*} [Field F] {m₁ n₁ m₂ n₂ : ℕ}
    (D₁ : RectFerrersDiagram m₁ n₁) (D₂ : RectFerrersDiagram m₂ n₂)
    (m₃ n₃ : ℕ) (hm₃ : m₁ ≤ m₃) (hn₃ : n₂ ≤ n₃) {k δ₁ δ₂ : ℕ}
    (h₁ : ∃ C₁ : Submodule F (Matrix (Fin m₁) (Fin n₁) F), IsFDRMC F D₁ k δ₁ C₁)
    (h₂ : ∃ C₂ : Submodule F (Matrix (Fin m₂) (Fin n₂) F), IsFDRMC F D₂ k δ₂ C₂) :
    ∃ C : Submodule F (Matrix (Fin (m₂ + m₃)) (Fin (n₁ + n₃)) F),
      IsFDRMC F (combineDiagram D₁ D₂ m₃ n₃ hm₃ hn₃) k (δ₁ + δ₂) C := by
  rcases h₁ with ⟨C₁, hC₁⟩; rcases h₂ with ⟨C₂, hC₂⟩; rw [isFDRMC_iff] at hC₁ hC₂
  rcases hC₁ with ⟨hsub₁, hdim₁, hrank₁⟩; rcases hC₂ with ⟨hsub₂, hdim₂, hrank₂⟩
  let φ : C₁ ≃ₗ[F] C₂ := LinearEquiv.ofFinrankEq C₁ C₂ (hdim₁.trans hdim₂.symm)
  let diagEntry : C₁ → Fin (m₂ + m₃) → Fin (n₁ + n₃) → F := fun x i j ↦
    if hi₁ : i.val < m₁ then if hj₁ : j.val < n₁ then x.1 ⟨i.val, hi₁⟩ ⟨j.val, hj₁⟩ else 0
    else if _ : m₃ ≤ i.val then
      if _ : n₁ + (n₃ - n₂) ≤ j.val then
        (φ x).1 ⟨i.val - m₃, by have := i.isLt; omega⟩
          ⟨j.val - (n₁ + (n₃ - n₂)), by have := j.isLt; omega⟩
      else 0
    else 0
  let diagMap : C₁ →ₗ[F] Matrix (Fin (m₂ + m₃)) (Fin (n₁ + n₃)) F :=
    { toFun := diagEntry
      map_add' := fun x y ↦ by
        ext i j; change diagEntry (x + y) i j = diagEntry x i j + diagEntry y i j
        have hφ : ∀ r s, (φ (x + y)).1 r s = (φ x).1 r s + (φ y).1 r s := fun r s ↦
          congr_fun (congr_fun (congrArg Subtype.val (map_add φ x y)) r) s
        dsimp only [diagEntry]
        split_ifs
        · rfl
        · exact (add_zero 0).symm
        · exact hφ _ _
        · exact (add_zero 0).symm
        · exact (add_zero 0).symm
      map_smul' := fun c x ↦ by
        ext i j; change diagEntry (c • x) i j = c * diagEntry x i j
        have hφ : ∀ r s, (φ (c • x)).1 r s = c * (φ x).1 r s := fun r s ↦
          congr_fun (congr_fun (congrArg Subtype.val (map_smul φ c x)) r) s
        dsimp only [diagEntry]
        split_ifs
        · rfl
        · exact (mul_zero c).symm
        · exact hφ _ _
        · exact (mul_zero c).symm
        · exact (mul_zero c).symm }
  have hdiag_apply : ∀ (x : C₁) (i : Fin (m₂ + m₃)) (j : Fin (n₁ + n₃)),
      diagMap x i j = diagEntry x i j := fun _ _ _ ↦ rfl
  have hdiag_inj : Function.Injective diagMap := by
    intro x y h; apply Subtype.ext; ext i j
    have hval := congr_fun (congr_fun h ⟨i.val, by have := i.isLt; omega⟩)
      ⟨j.val, by have := j.isLt; omega⟩
    simpa [hdiag_apply, diagEntry, i.isLt, j.isLt] using hval
  have hdiag_rank : ∀ x : C₁, x.1.rank + (φ x).1.rank ≤ (diagMap x).rank := by
    intro x
    let ι₂ : Fin n₂ ↪ Fin (n₁ + n₃) :=
      ⟨fun j ↦ ⟨n₁ + (n₃ - n₂) + j.val, by have := j.isLt; omega⟩,
        fun _ _ h ↦ Fin.ext (by have hv := Fin.mk.inj_iff.mp h; omega)⟩
    have hι₂_val : ∀ k : Fin n₂, (ι₂ k).val = n₁ + (n₃ - n₂) + k.val := fun _ ↦ rfl
    let π : LinearMap.ker (diagMap x).mulVecLin →ₗ[F]
        LinearMap.ker x.1.mulVecLin × LinearMap.ker (φ x).1.mulVecLin × (Fin (n₃ - n₂) → F) :=
      { toFun := fun v ↦
          (⟨fun j : Fin n₁ ↦ v.1 ⟨j.val, by have := j.isLt; omega⟩, by
              rw [LinearMap.mem_ker]; ext i
              have hval := congr_fun (LinearMap.mem_ker.mp v.2) ⟨i.val, by have := i.isLt; omega⟩
              change ∑ j : Fin (n₁ + n₃), diagMap x ⟨i.val, _⟩ j * v.1 j = 0 at hval
              rw [Fin.sum_univ_add] at hval
              have hright : ∑ j : Fin n₃,
                  diagMap x ⟨i.val, by have := i.isLt; omega⟩ (Fin.natAdd n₁ j) *
                    v.1 (Fin.natAdd n₁ j) = 0 :=
                Finset.sum_eq_zero fun j _ ↦ by simp [hdiag_apply, diagEntry, i.isLt]
              rw [hright, add_zero] at hval
              exact (Finset.sum_congr rfl fun j _ ↦ by
                simp only [hdiag_apply, diagEntry, Fin.val_castAdd, i.isLt, j.isLt, ↓reduceDIte]
                rfl).symm.trans hval⟩,
           ⟨fun j : Fin n₂ ↦ v.1 (ι₂ j), by
              rw [LinearMap.mem_ker]; ext i
              have hi_not : ¬ m₃ + i.val < m₁ := by omega
              have hi_ge : m₃ ≤ m₃ + i.val := Nat.le_add_right m₃ i.val
              have hval := congr_fun (LinearMap.mem_ker.mp v.2)
                ⟨m₃ + i.val, by have := i.isLt; omega⟩
              change ∑ j : Fin (n₁ + n₃), diagMap x ⟨m₃ + i.val, _⟩ j * v.1 j = 0 at hval
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι₂))] at hval
              · rw [Finset.sum_map] at hval
                exact (Finset.sum_congr rfl fun j _ ↦ by
                  have hj_ge : n₁ + (n₃ - n₂) ≤ (ι₂ j).val := Nat.le_add_right _ _
                  have hj_eq : (⟨(ι₂ j).val - (n₁ + (n₃ - n₂)),
                      by have := (ι₂ j).isLt; omega⟩ : Fin n₂) = j :=
                    Fin.ext (by simp only [hι₂_val]; omega)
                  simp only [hdiag_apply, diagEntry, hi_not, hi_ge, hj_ge, ↓reduceDIte,
                    Nat.add_sub_cancel_left, hj_eq]).symm.trans hval
              · intro j _ hj
                have hj₂ : ¬ n₁ + (n₃ - n₂) ≤ j.val := fun hge ↦ hj (Finset.mem_map.mpr
                  ⟨⟨j.val - (n₁ + (n₃ - n₂)), by have := j.isLt; omega⟩, Finset.mem_univ _,
                    Fin.ext (by simp only [hι₂_val]; omega)⟩)
                simp [hdiag_apply, diagEntry, hi_not, hi_ge, hj₂]⟩,
           fun j : Fin (n₃ - n₂) ↦ v.1 ⟨n₁ + j.val, by have := j.isLt; omega⟩)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hπ_inj : Function.Injective π := by
      intro u v h; apply Subtype.ext; ext j
      by_cases hj₁ : j.val < n₁
      · exact congr_fun (congrArg Subtype.val (congrArg Prod.fst h)) ⟨j.val, hj₁⟩
      · by_cases hj₂ : j.val < n₁ + (n₃ - n₂)
        · have h3 : u.1 ⟨n₁ + (j.val - n₁), by omega⟩ = v.1 ⟨n₁ + (j.val - n₁), by omega⟩ :=
            congr_fun (congrArg Prod.snd (congrArg Prod.snd h)) ⟨j.val - n₁, by omega⟩
          have hjeq : (⟨n₁ + (j.val - n₁), by omega⟩ : Fin (n₁ + n₃)) = j :=
            Fin.ext (by dsimp; omega)
          rwa [hjeq] at h3
        · have h2 : u.1 (ι₂ ⟨j.val - (n₁ + (n₃ - n₂)), by have := j.isLt; omega⟩) =
              v.1 (ι₂ ⟨j.val - (n₁ + (n₃ - n₂)), by have := j.isLt; omega⟩) :=
            congr_fun (congrArg Subtype.val (congrArg Prod.fst (congrArg Prod.snd h)))
              ⟨j.val - (n₁ + (n₃ - n₂)), by have := j.isLt; omega⟩
          have hjeq : ι₂ ⟨j.val - (n₁ + (n₃ - n₂)), by have := j.isLt; omega⟩ = j :=
            Fin.ext (by simp only [hι₂_val]; omega)
          rwa [hjeq] at h2
    have hle := LinearMap.finrank_le_finrank_of_injective hπ_inj
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at hle
    have hrn := LinearMap.finrank_range_add_finrank_ker (diagMap x).mulVecLin
    have hrn₁ := LinearMap.finrank_range_add_finrank_ker x.1.mulVecLin
    have hrn₂ := LinearMap.finrank_range_add_finrank_ker (φ x).1.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn hrn₁ hrn₂
    have hr0 : (diagMap x).rank = Module.finrank F (LinearMap.range (diagMap x).mulVecLin) := rfl
    have hr1 : x.1.rank = Module.finrank F (LinearMap.range x.1.mulVecLin) := rfl
    have hr2 : (φ x).1.rank = Module.finrank F (LinearMap.range (φ x).1.mulVecLin) := rfl; omega
  refine ⟨LinearMap.range diagMap, ?_⟩; rw [isFDRMC_iff]
  refine ⟨?_, by rw [LinearMap.finrank_range_of_inj hdiag_inj, hdim₁], ?_⟩
  · rintro _ ⟨x, rfl⟩ i j hij
    change (combineDiagram D₁ D₂ m₃ n₃ hm₃ hn₃).colHeight j ≤ i.val at hij
    dsimp only [combineDiagram] at hij; rw [hdiag_apply]; dsimp only [diagEntry]
    split_ifs with hi₁ hj₁ hi₂ hj₂
    · simp only [hj₁, ↓reduceDIte] at hij; exact hsub₁ x.2 ⟨i.val, hi₁⟩ ⟨j.val, hj₁⟩ hij
    · rfl
    · have hnot₁ : ¬ j.val < n₁ := by omega
      have hnot₂ : ¬ j.val < n₁ + (n₃ - n₂) := by omega
      simp only [hnot₁, hnot₂, ↓reduceDIte] at hij
      exact hsub₂ (φ x).2 ⟨i.val - m₃, by have := i.isLt; omega⟩
        ⟨j.val - (n₁ + (n₃ - n₂)), by have := j.isLt; omega⟩ (by dsimp; omega)
    · rfl
    · rfl
  · rintro _ ⟨x, rfl⟩ hne; have hx0 : x ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hr1 := hrank₁ x.1 x.2 (Subtype.coe_ne_coe.mpr hx0)
    have hr2 := hrank₂ (φ x).1 (φ x).2 (Subtype.coe_ne_coe.mpr (φ.map_ne_zero_iff.mpr hx0))
    have hr := hdiag_rank x; omega

/-- Alias for `exists_isFDRMC_combineDiagram`. -/
theorem exists_isFDRMC_blockFerrersDiagram {F : Type*} [Field F] {m₁ n₁ m₂ n₂ : ℕ}
    (D₁ : RectFerrersDiagram m₁ n₁) (D₂ : RectFerrersDiagram m₂ n₂)
    (m₃ n₃ : ℕ) (hm₃ : m₁ ≤ m₃) (hn₃ : n₂ ≤ n₃) {k δ₁ δ₂ : ℕ}
    (h₁ : ∃ C₁ : Submodule F (Matrix (Fin m₁) (Fin n₁) F), IsFDRMC F D₁ k δ₁ C₁)
    (h₂ : ∃ C₂ : Submodule F (Matrix (Fin m₂) (Fin n₂) F), IsFDRMC F D₂ k δ₂ C₂) :
    ∃ C : Submodule F (Matrix (Fin (m₂ + m₃)) (Fin (n₁ + n₃)) F),
      IsFDRMC F (blockFerrersDiagram D₁ D₂ m₃ n₃ hm₃ hn₃) k (δ₁ + δ₂) C :=
  exists_isFDRMC_combineDiagram D₁ D₂ m₃ n₃ hm₃ hn₃ h₁ h₂

end Papers.arxiv_2510_27071
