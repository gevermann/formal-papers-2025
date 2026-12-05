module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13581.CorrelationWick
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Fock-Space Spin Factorization, Hadamard Rotation, and Spin-Split Trace Positivity

Constructs the tensor-factorized spin decomposition `spinUpFock` / `spinDownFock` on Fock space
`ExteriorAlgebra ℂ (SpinSite Γ → ℂ)`, Jordan–Wigner sign operator `spinParitySign`, spin Hadamard
unitary `hadamardUnitary` mapping HS channel 2 to channel 1, Shiba unitary conjugations on
`hsSiteOp1`/`hsSiteOp2`, and the spin-split trace nonnegativity theorem
`spinSplit_exp_list_trace_nonneg` ($(\mathrm{Tr}\,A)^2 \ge 0$ and $|\mathrm{Tr}\,A|^2 \ge 0$).
-/

public section
noncomputable section

namespace Papers.arxiv_2511_13581

open Matrix

section ImportedDefAPI
variable {Γ : Type*}
private lemma finsetLexEquiv_symm_eq (s : Finset (SpinSite Γ)) :
    (finsetLexEquiv Γ).symm s = s.map toLex.toEmbedding := rfl
private lemma fockBasis_eq [Fintype Γ] [LinearOrder Γ] (s : Finset (SpinSite Γ)) :
    fockBasis Γ s =
      (Module.Basis.ExteriorAlgebra (singleParticleBasis Γ)).reindex
        (finsetLexEquiv Γ) s := rfl
private lemma singleParticleBasis_eq [Fintype Γ] [DecidableEq Γ] (x : Lex (SpinSite Γ)) :
    singleParticleBasis Γ x = Pi.single (ofLex x) (1 : ℂ) := by
  ext y
  change ((Pi.basisFun ℂ (SpinSite Γ)).reindex toLex) x y = _
  rw [Module.Basis.reindex_apply, Pi.basisFun_apply]
  simp [Pi.single_apply]
private lemma createOp_eq [DecidableEq Γ] (p : SpinSite Γ) (x : FockSpace Γ) :
    createOp p x = ExteriorAlgebra.ι ℂ (Pi.single p (1 : ℂ)) * x := rfl
private lemma annihilOp_eq (p : SpinSite Γ) (x : FockSpace Γ) :
    annihilOp p x =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (SpinSite Γ → ℂ)))
        (LinearMap.proj p) x := rfl
private lemma createMat_eq [Fintype Γ] [LinearOrder Γ] (p : SpinSite Γ) :
    createMat p = fockToMat (createOp p) := rfl
private lemma annihilMat_eq [Fintype Γ] [LinearOrder Γ] (p : SpinSite Γ) :
    annihilMat p = fockToMat (annihilOp p) := rfl
private lemma fockToMat_eq [Fintype Γ] [LinearOrder Γ] (T : FockSpace Γ →ₗ[ℂ] FockSpace Γ) :
    fockToMat T = LinearMap.toMatrixAlgEquiv (fockBasis Γ) T := rfl
private lemma majoranaA_eq [Fintype Γ] [LinearOrder Γ] (p : SpinSite Γ) :
    majoranaA p = annihilMat p + createMat p := rfl
private lemma majoranaB_eq [Fintype Γ] [LinearOrder Γ] (p : SpinSite Γ) :
    majoranaB p = (-Complex.I) • (annihilMat p - createMat p) := rfl
private lemma hubbardH0_eq [Fintype Γ] [LinearOrder Γ] (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) :
    hubbardH0 (Γ := Γ) ε μ r s = (Complex.I / 2) • (
      (∑ i : Γ, ∑ j : Γ, ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
        (majoranaA (.up, i) * majoranaB (.up, j) +
          majoranaA (.down, i) * majoranaB (.down, j))) +
      ((s - r : ℝ) : ℂ) • (∑ j : Γ, majoranaA (.up, j) * majoranaB (.down, j)) +
      ((s + r : ℝ) : ℂ) • (∑ j : Γ, majoranaA (.down, j) * majoranaB (.up, j))) := rfl
private lemma hsSiteOp1_eq [Fintype Γ] [LinearOrder Γ] (ε₁ : ℝ) (j : Γ) :
    hsSiteOp1 (Γ := Γ) ε₁ j = majoranaA (.up, j) * majoranaB (.up, j) -
      (ε₁ : ℂ) • (majoranaA (.down, j) * majoranaB (.down, j)) := rfl
private lemma hsSiteOp2_eq [Fintype Γ] [LinearOrder Γ] (ε₂ : ℝ) (j : Γ) :
    hsSiteOp2 (Γ := Γ) ε₂ j = majoranaA (.up, j) * majoranaB (.down, j) +
      (ε₂ : ℂ) • (majoranaA (.down, j) * majoranaB (.up, j)) := rfl
end ImportedDefAPI

section SpinFactorization

private lemma exp_map_star_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    (NormedSpace.exp M).map star = NormedSpace.exp (M.map star) := by
  have hmap : ∀ N : Matrix ι ι ℂ, N.map star = (Nᵀ)ᴴ := fun N ↦ by ext i j; simp
  rw [hmap (NormedSpace.exp M), ← Matrix.exp_transpose, ← Matrix.exp_conjTranspose, ← hmap M]

private lemma map_star_mul_aux {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_star_one_aux {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℂ).map star = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem list_prod_flatMap {α β : Type*} [Monoid β] (l : List α) (f : α → List β) :
    ((l.flatMap f).map id).prod = (l.map fun a ↦ (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      List.map_id] at ih ⊢
    rw [ih]

private def upEmb (Γ : Type*) : Γ ↪ SpinSite Γ where
  toFun i := (.up, i)
  inj' _ _ h := (Prod.mk.inj h).2

private def downEmb (Γ : Type*) : Γ ↪ SpinSite Γ where
  toFun i := (.down, i)
  inj' _ _ h := (Prod.mk.inj h).2

@[simp] private lemma upEmb_apply {Γ : Type*} (i : Γ) : upEmb Γ i = (.up, i) := rfl
@[simp] private lemma downEmb_apply {Γ : Type*} (i : Γ) : downEmb Γ i = (.down, i) := rfl

private def upSet {Γ : Type*} (u : Finset Γ) : Finset (SpinSite Γ) := u.map (upEmb Γ)

private def downSet {Γ : Type*} (d : Finset Γ) : Finset (SpinSite Γ) := d.map (downEmb Γ)

@[simp] private lemma mem_upSet {Γ : Type*} (u : Finset Γ) (p : SpinSite Γ) :
    p ∈ upSet u ↔ p.1 = .up ∧ p.2 ∈ u := by
  rcases p with ⟨σ, j⟩
  cases σ <;> simp [upSet, Prod.ext_iff]

@[simp] private lemma mem_downSet {Γ : Type*} (d : Finset Γ) (p : SpinSite Γ) :
    p ∈ downSet d ↔ p.1 = .down ∧ p.2 ∈ d := by
  rcases p with ⟨σ, j⟩
  cases σ <;> simp [downSet, Prod.ext_iff]

private def spinPairEquiv (Γ : Type*) [DecidableEq Γ] :
    (Finset Γ × Finset Γ) ≃ Finset (SpinSite Γ) where
  toFun p := upSet p.1 ∪ downSet p.2
  invFun s :=
    (s.preimage (upEmb Γ) (upEmb Γ).injective.injOn,
     s.preimage (downEmb Γ) (downEmb Γ).injective.injOn)
  left_inv p := Prod.ext
    (Finset.ext fun x ↦ by
      rw [Finset.mem_preimage, Finset.mem_union, mem_upSet, mem_downSet, upEmb_apply]; simp)
    (Finset.ext fun x ↦ by
      rw [Finset.mem_preimage, Finset.mem_union, mem_upSet, mem_downSet, downEmb_apply]; simp)
  right_inv s := by ext ⟨σ, j⟩; cases σ <;> simp

private lemma spinPairEquiv_apply {Γ : Type*} [DecidableEq Γ] (u d : Finset Γ) :
    spinPairEquiv Γ (u, d) = upSet u ∪ downSet d := rfl

private lemma spinPairEquiv_symm_upSet_union {Γ : Type*} [DecidableEq Γ] (u d : Finset Γ) :
    (spinPairEquiv Γ).symm (upSet u ∪ downSet d) = (u, d) := by
  rw [← spinPairEquiv_apply, Equiv.symm_apply_apply]

private noncomputable def lexSort {Γ : Type*} [LinearOrder Γ]
    (t : Finset (Lex (SpinSite Γ))) : List (Lex (SpinSite Γ)) :=
  List.ofFn fun i : Fin t.card ↦ t.orderEmbOfFin rfl i

private lemma lexSort_pairwise {Γ : Type*} [LinearOrder Γ]
    (t : Finset (Lex (SpinSite Γ))) : (lexSort t).Pairwise (· < ·) :=
  List.pairwise_ofFn.mpr fun _ _ h ↦ (t.orderEmbOfFin rfl).strictMono h

private lemma lexSort_nodup {Γ : Type*} [LinearOrder Γ]
    (t : Finset (Lex (SpinSite Γ))) : (lexSort t).Nodup :=
  (lexSort_pairwise t).imp ne_of_lt

private lemma mem_lexSort {Γ : Type*} [LinearOrder Γ]
    (t : Finset (Lex (SpinSite Γ))) (x : Lex (SpinSite Γ)) :
    x ∈ lexSort t ↔ x ∈ t := by
  have hsub : (lexSort t).toFinset ⊆ t := by
    intro y hy
    rw [List.mem_toFinset, lexSort, List.mem_ofFn] at hy
    rcases hy with ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem t rfl i
  have hcard : (lexSort t).toFinset.card = t.card := by
    rw [List.toFinset_card_of_nodup (lexSort_nodup t), lexSort, List.length_ofFn]
  have hset : (lexSort t).toFinset = t := Finset.eq_of_subset_of_card_le hsub hcard.ge
  rw [← List.mem_toFinset, hset]

private lemma mem_finsetLexEquiv_symm {Γ : Type*} (s : Finset (SpinSite Γ))
    (x : Lex (SpinSite Γ)) : x ∈ (finsetLexEquiv Γ).symm s ↔ ofLex x ∈ s := by
  rw [finsetLexEquiv_symm_eq]; simp

private lemma fockBasis_eq_lexSort_prod {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (s : Finset (SpinSite Γ)) :
    fockBasis Γ s = ((lexSort ((finsetLexEquiv Γ).symm s)).map
      fun x ↦ ExteriorAlgebra.ι ℂ (Pi.single (ofLex x) (1 : ℂ))).prod := by
  rw [fockBasis_eq, Module.Basis.reindex_apply,
    ExteriorAlgebra.basis_apply_ofCard (singleParticleBasis Γ)
      (rfl : ((finsetLexEquiv Γ).symm s).card = _)]
  change ExteriorAlgebra.ιMulti ℂ ((finsetLexEquiv Γ).symm s).card
      (singleParticleBasis Γ ∘ Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.ofCard (rfl : ((finsetLexEquiv Γ).symm s).card = _))) = _
  rw [ExteriorAlgebra.ιMulti_apply]
  simp only [lexSort, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
  dsimp only [Function.comp_apply]
  rw [singleParticleBasis_eq]; rfl

private lemma up_lt_down_lex {Γ : Type*} [LinearOrder Γ] (i j : Γ) :
    toLex ((.up, i) : SpinSite Γ) < toLex (.down, j) := by
  rw [Prod.Lex.lt_iff]
  left; exact show Spin.up < Spin.down by decide

private lemma fockBasis_upSet_union_downSet {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (u d : Finset Γ) :
    fockBasis Γ (upSet u ∪ downSet d) = fockBasis Γ (upSet u) * fockBasis Γ (downSet d) := by
  rw [fockBasis_eq_lexSort_prod, fockBasis_eq_lexSort_prod, fockBasis_eq_lexSort_prod,
    ← List.prod_append, ← List.map_append]
  congr 2
  set l := lexSort ((finsetLexEquiv Γ).symm (upSet u ∪ downSet d))
  set l₁ := lexSort ((finsetLexEquiv Γ).symm (upSet u))
  set l₂ := lexSort ((finsetLexEquiv Γ).symm (downSet d))
  have hp12 : (l₁ ++ l₂).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨lexSort_pairwise _, lexSort_pairwise _, fun a ha b hb ↦ ?_⟩
    rw [mem_lexSort, mem_finsetLexEquiv_symm] at ha hb
    obtain ⟨ha1, _⟩ := (mem_upSet u _).mp ha
    obtain ⟨hb1, _⟩ := (mem_downSet d _).mp hb
    have hlt : toLex ((.up, (ofLex a).2) : SpinSite Γ) < toLex (.down, (ofLex b).2) :=
      up_lt_down_lex _ _
    rwa [← ha1, ← hb1, Prod.eta, Prod.eta] at hlt
  have hnd12 : (l₁ ++ l₂).Nodup := hp12.imp ne_of_lt
  have hmem : ∀ x, x ∈ l ↔ x ∈ l₁ ++ l₂ := fun x ↦ by
    simp only [l, l₁, l₂, List.mem_append, mem_lexSort, mem_finsetLexEquiv_symm, Finset.mem_union]
  have hperm : List.Perm l (l₁ ++ l₂) :=
    (List.subperm_of_subset (lexSort_nodup _) fun x hx ↦ (hmem x).mp hx).antisymm
      (List.subperm_of_subset hnd12 fun x hx ↦ (hmem x).mpr hx)
  exact hperm.eq_of_pairwise' (lexSort_pairwise _) hp12

private def spinFlipLin (Γ : Type*) : (SpinSite Γ → ℂ) →ₗ[ℂ] (SpinSite Γ → ℂ) where
  toFun v p := v (p.1.flip, p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def spinSwapAlg (Γ : Type*) : FockSpace Γ →ₐ[ℂ] FockSpace Γ :=
  ExteriorAlgebra.lift ℂ
    ⟨(ExteriorAlgebra.ι ℂ).comp (spinFlipLin Γ), fun _ ↦ ExteriorAlgebra.ι_sq_zero _⟩

private lemma spinSwapAlg_iota {Γ : Type*} (v : SpinSite Γ → ℂ) :
    spinSwapAlg Γ (ExteriorAlgebra.ι ℂ v) = ExteriorAlgebra.ι ℂ (spinFlipLin Γ v) :=
  ExteriorAlgebra.lift_ι_apply ℂ _ _ v

private lemma spinFlipLin_single {Γ : Type*} [DecidableEq Γ] (σ : Spin) (j : Γ) :
    spinFlipLin Γ (Pi.single (σ, j) (1 : ℂ)) = Pi.single (σ.flip, j) (1 : ℂ) := by
  ext ⟨τ, k⟩
  cases σ <;> cases τ <;> by_cases h : k = j <;> simp [spinFlipLin, Pi.single_apply, h]

private lemma lexSort_downSet_eq_map_upSet {Γ : Type*} [LinearOrder Γ] (d : Finset Γ) :
    lexSort ((finsetLexEquiv Γ).symm (downSet d)) =
      (lexSort ((finsetLexEquiv Γ).symm (upSet d))).map
        fun x ↦ toLex ((.down, (ofLex x).2) : SpinSite Γ) := by
  set l := lexSort ((finsetLexEquiv Γ).symm (downSet d))
  set lu := lexSort ((finsetLexEquiv Γ).symm (upSet d))
  set f : Lex (SpinSite Γ) → Lex (SpinSite Γ) := fun x ↦ toLex ((.down, (ofLex x).2) : SpinSite Γ)
  set l' := lu.map f
  have hpw' : l'.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine List.pairwise_iff_getElem.mpr fun p q hp hq hpq ↦ ?_
    have hlt := (List.pairwise_iff_getElem.mp
      (lexSort_pairwise ((finsetLexEquiv Γ).symm (upSet d)))) p q hp hq hpq
    have ha : lu[p] ∈ lu := List.getElem_mem hp
    have hb : lu[q] ∈ lu := List.getElem_mem hq
    rw [mem_lexSort, mem_finsetLexEquiv_symm] at ha hb
    obtain ⟨ha1, _⟩ := (mem_upSet d _).mp ha
    obtain ⟨hb1, _⟩ := (mem_upSet d _).mp hb
    have hlt' : toLex ((Spin.up, (ofLex lu[p]).2) : SpinSite Γ) <
        toLex ((Spin.up, (ofLex lu[q]).2) : SpinSite Γ) := by
      change lu[p] < lu[q] at hlt
      rw [← toLex_ofLex lu[p], ← toLex_ofLex lu[q], ← Prod.eta (ofLex lu[p]),
        ← Prod.eta (ofLex lu[q]), ha1, hb1] at hlt
      exact hlt
    have hij : (ofLex lu[p]).2 < (ofLex lu[q]).2 := by
      rcases Prod.Lex.lt_iff.mp hlt' with h1 | ⟨_, h2⟩
      · cases h1
      · exact h2
    exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hij⟩)
  have hnd' : l'.Nodup := hpw'.imp ne_of_lt
  have hmem : ∀ x, x ∈ l ↔ x ∈ l' := fun x ↦ by
    simp only [l, l', lu, List.mem_map, mem_lexSort, mem_finsetLexEquiv_symm]
    constructor
    · intro hx
      obtain ⟨hx1, hx2⟩ := (mem_downSet d _).mp hx
      refine ⟨toLex ((.up, (ofLex x).2) : SpinSite Γ), ?_, ?_⟩
      · simp [hx2]
      · exact ofLex.injective (Prod.ext hx1.symm rfl)
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨_, hy2⟩ := (mem_upSet d _).mp hy
      simp [f, hy2]
  have hperm : List.Perm l l' :=
    (List.subperm_of_subset (lexSort_nodup _) fun x hx ↦ (hmem x).mp hx).antisymm
      (List.subperm_of_subset hnd' fun x hx ↦ (hmem x).mpr hx)
  exact hperm.eq_of_pairwise' (lexSort_pairwise _) hpw'

private lemma spinSwapAlg_fockBasis_upSet {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (d : Finset Γ) :
    spinSwapAlg Γ (fockBasis Γ (upSet d)) = fockBasis Γ (downSet d) := by
  rw [fockBasis_eq_lexSort_prod, fockBasis_eq_lexSort_prod, lexSort_downSet_eq_map_upSet,
    map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun x hx ↦ ?_
  rw [mem_lexSort, mem_finsetLexEquiv_symm] at hx
  obtain ⟨hx1, _⟩ := (mem_upSet d _).mp hx
  simp only [Function.comp_apply, spinSwapAlg_iota, ofLex_toLex]
  rw [show ofLex x = (.up, (ofLex x).2) from Prod.ext hx1 rfl, spinFlipLin_single]
  rfl

private lemma spinSwapAlg_createOp {Γ : Type*} [DecidableEq Γ] (σ : Spin) (j : Γ)
    (x : FockSpace Γ) :
    spinSwapAlg Γ (createOp (σ, j) x) = createOp (σ.flip, j) (spinSwapAlg Γ x) := by
  simp only [createOp_eq, map_mul, spinSwapAlg_iota, spinFlipLin_single]

private noncomputable def singleCreateMat {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (i : Γ) :
    Matrix (Finset Γ) (Finset Γ) ℂ :=
  Matrix.of fun u₁ u₂ ↦ createMat (.up, i) (upSet u₁) (upSet u₂)

private noncomputable def singleAnnihilMat {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (i : Γ) :
    Matrix (Finset Γ) (Finset Γ) ℂ :=
  Matrix.of fun u₁ u₂ ↦ annihilMat (.up, i) (upSet u₁) (upSet u₂)

/-- Spin-up Fock-space operator $A \otimes I$ in the `spinPairEquiv` tensor basis. -/
noncomputable def spinUpFock {Γ : Type*} [DecidableEq Γ]
    (A : Matrix (Finset Γ) (Finset Γ) ℂ) : FockMat Γ :=
  Matrix.of fun s t ↦
    let ps := (spinPairEquiv Γ).symm s
    let pt := (spinPairEquiv Γ).symm t
    if ps.2 = pt.2 then A ps.1 pt.1 else 0

/-- Spin-down Fock-space operator $I \otimes B$ in the `spinPairEquiv` tensor basis. -/
noncomputable def spinDownFock {Γ : Type*} [DecidableEq Γ]
    (B : Matrix (Finset Γ) (Finset Γ) ℂ) : FockMat Γ :=
  Matrix.of fun s t ↦
    let ps := (spinPairEquiv Γ).symm s
    let pt := (spinPairEquiv Γ).symm t
    if ps.1 = pt.1 then B ps.2 pt.2 else 0

theorem spinUpFock_mul {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A₁ A₂ : Matrix (Finset Γ) (Finset Γ) ℂ) :
    spinUpFock A₁ * spinUpFock A₂ = spinUpFock (A₁ * A₂) := by
  ext s t
  rw [Matrix.mul_apply, ← (spinPairEquiv Γ).sum_comp]
  simp only [spinUpFock, Matrix.of_apply, Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  by_cases hd : ((spinPairEquiv Γ).symm s).2 = ((spinPairEquiv Γ).symm t).2
  · simp only [hd, ↓reduceIte]
    rw [Finset.sum_eq_single ((spinPairEquiv Γ).symm s).2]
    · simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [hd, ↓reduceIte]
    · intro d _ hds
      rw [hd] at hds
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      simp [hds.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hs : ((spinPairEquiv Γ).symm s).2 = d
    · subst hs; simp [hd]
    · simp [hs]

theorem spinDownFock_mul {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (B₁ B₂ : Matrix (Finset Γ) (Finset Γ) ℂ) :
    spinDownFock B₁ * spinDownFock B₂ = spinDownFock (B₁ * B₂) := by
  ext s t
  rw [Matrix.mul_apply, ← (spinPairEquiv Γ).sum_comp]
  simp only [spinDownFock, Matrix.of_apply, Equiv.symm_apply_apply, Fintype.sum_prod_type]
  by_cases hu : ((spinPairEquiv Γ).symm s).1 = ((spinPairEquiv Γ).symm t).1
  · simp only [hu, ↓reduceIte]
    rw [Finset.sum_eq_single ((spinPairEquiv Γ).symm s).1]
    · simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [hu, ↓reduceIte]
    · intro u _ hus
      rw [hu] at hus
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      simp [hus.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hu, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
    by_cases hs : ((spinPairEquiv Γ).symm s).1 = u
    · subst hs; simp [hu]
    · simp [hs]

theorem spinUpFock_one {Γ : Type*} [DecidableEq Γ] :
    spinUpFock (1 : Matrix (Finset Γ) (Finset Γ) ℂ) = 1 := by
  ext s t
  simp only [spinUpFock, Matrix.of_apply, Matrix.one_apply]
  by_cases h : s = t
  · subst h; simp
  · have hne : (spinPairEquiv Γ).symm s ≠ (spinPairEquiv Γ).symm t :=
      fun heq ↦ h ((spinPairEquiv Γ).symm.injective heq)
    by_cases h2 : ((spinPairEquiv Γ).symm s).2 = ((spinPairEquiv Γ).symm t).2
    · have h1 : ((spinPairEquiv Γ).symm s).1 ≠ ((spinPairEquiv Γ).symm t).1 :=
        fun heq ↦ hne (Prod.ext heq h2)
      simp [h2, h1, h]
    · simp [h2, h]

theorem spinDownFock_one {Γ : Type*} [DecidableEq Γ] :
    spinDownFock (1 : Matrix (Finset Γ) (Finset Γ) ℂ) = 1 := by
  ext s t
  simp only [spinDownFock, Matrix.of_apply, Matrix.one_apply]
  by_cases h : s = t
  · subst h; simp
  · have hne : (spinPairEquiv Γ).symm s ≠ (spinPairEquiv Γ).symm t :=
      fun heq ↦ h ((spinPairEquiv Γ).symm.injective heq)
    by_cases h1 : ((spinPairEquiv Γ).symm s).1 = ((spinPairEquiv Γ).symm t).1
    · have h2 : ((spinPairEquiv Γ).symm s).2 ≠ ((spinPairEquiv Γ).symm t).2 :=
        fun heq ↦ hne (Prod.ext h1 heq)
      simp [h1, h2, h]
    · simp [h1, h]

theorem spinUpFock_add {Γ : Type*} [DecidableEq Γ]
    (A₁ A₂ : Matrix (Finset Γ) (Finset Γ) ℂ) :
    spinUpFock (A₁ + A₂) = spinUpFock A₁ + spinUpFock A₂ := by
  ext s t; by_cases h : ((spinPairEquiv Γ).symm s).2 = ((spinPairEquiv Γ).symm t).2 <;>
    simp [spinUpFock, h]

theorem spinDownFock_add {Γ : Type*} [DecidableEq Γ]
    (B₁ B₂ : Matrix (Finset Γ) (Finset Γ) ℂ) :
    spinDownFock (B₁ + B₂) = spinDownFock B₁ + spinDownFock B₂ := by
  ext s t; by_cases h : ((spinPairEquiv Γ).symm s).1 = ((spinPairEquiv Γ).symm t).1 <;>
    simp [spinDownFock, h]

theorem spinUpFock_sub {Γ : Type*} [DecidableEq Γ]
    (A₁ A₂ : Matrix (Finset Γ) (Finset Γ) ℂ) :
    spinUpFock (A₁ - A₂) = spinUpFock A₁ - spinUpFock A₂ := by
  ext s t; by_cases h : ((spinPairEquiv Γ).symm s).2 = ((spinPairEquiv Γ).symm t).2 <;>
    simp [spinUpFock, h]

theorem spinDownFock_sub {Γ : Type*} [DecidableEq Γ]
    (B₁ B₂ : Matrix (Finset Γ) (Finset Γ) ℂ) :
    spinDownFock (B₁ - B₂) = spinDownFock B₁ - spinDownFock B₂ := by
  ext s t; by_cases h : ((spinPairEquiv Γ).symm s).1 = ((spinPairEquiv Γ).symm t).1 <;>
    simp [spinDownFock, h]

theorem spinUpFock_smul {Γ : Type*} [DecidableEq Γ] (c : ℂ)
    (A : Matrix (Finset Γ) (Finset Γ) ℂ) :
    spinUpFock (c • A) = c • spinUpFock A := by
  ext s t; by_cases h : ((spinPairEquiv Γ).symm s).2 = ((spinPairEquiv Γ).symm t).2 <;>
    simp [spinUpFock, h]

theorem spinDownFock_smul {Γ : Type*} [DecidableEq Γ] (c : ℂ)
    (B : Matrix (Finset Γ) (Finset Γ) ℂ) :
    spinDownFock (c • B) = c • spinDownFock B := by
  ext s t; by_cases h : ((spinPairEquiv Γ).symm s).1 = ((spinPairEquiv Γ).symm t).1 <;>
    simp [spinDownFock, h]

theorem sum_spinUpFock {Γ : Type*} [DecidableEq Γ] {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Finset Γ) (Finset Γ) ℂ) :
    (∑ x ∈ s, spinUpFock (f x)) = spinUpFock (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction with
  | empty => ext a b; simp [spinUpFock]
  | insert x xs hxs ih => rw [Finset.sum_insert hxs, Finset.sum_insert hxs, ih, spinUpFock_add]

theorem sum_spinDownFock {Γ : Type*} [DecidableEq Γ] {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Finset Γ) (Finset Γ) ℂ) :
    (∑ x ∈ s, spinDownFock (f x)) = spinDownFock (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction with
  | empty => ext a b; simp [spinDownFock]
  | insert x xs hxs ih => rw [Finset.sum_insert hxs, Finset.sum_insert hxs, ih, spinDownFock_add]

private lemma spinUpFock_mul_spinDownFock_entry {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A B : Matrix (Finset Γ) (Finset Γ) ℂ) (s t : Finset (SpinSite Γ)) :
    (spinUpFock A * spinDownFock B) s t =
      A ((spinPairEquiv Γ).symm s).1 ((spinPairEquiv Γ).symm t).1 *
        B ((spinPairEquiv Γ).symm s).2 ((spinPairEquiv Γ).symm t).2 := by
  rw [Matrix.mul_apply, ← (spinPairEquiv Γ).sum_comp]
  simp only [spinUpFock, spinDownFock, Matrix.of_apply, Equiv.symm_apply_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ((spinPairEquiv Γ).symm t).1]
  · rw [Finset.sum_eq_single ((spinPairEquiv Γ).symm s).2]
    · simp
    · intro d _ hds; simp [Ne.symm hds]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hut
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    simp [hut]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem spinUpFock_comm_spinDownFock {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A B : Matrix (Finset Γ) (Finset Γ) ℂ) :
    Commute (spinUpFock A) (spinDownFock B) := by
  change spinUpFock A * spinDownFock B = spinDownFock B * spinUpFock A
  ext s t
  rw [spinUpFock_mul_spinDownFock_entry, Matrix.mul_apply, ← (spinPairEquiv Γ).sum_comp]
  simp only [spinUpFock, spinDownFock, Matrix.of_apply, Equiv.symm_apply_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ((spinPairEquiv Γ).symm s).1]
  · rw [Finset.sum_eq_single ((spinPairEquiv Γ).symm t).2]
    · simp [mul_comm]
    · intro d _ hdt; simp [hdt]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hus
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    simp [Ne.symm hus]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem trace_spinUpFock_mul_spinDownFock {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A B : Matrix (Finset Γ) (Finset Γ) ℂ) :
    Matrix.trace (spinUpFock A * spinDownFock B) = Matrix.trace A * Matrix.trace B := by
  rw [Matrix.trace, ← (spinPairEquiv Γ).sum_comp]
  simp only [Matrix.diag_apply, spinUpFock_mul_spinDownFock_entry, Equiv.symm_apply_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, Matrix.trace]
  rw [Finset.sum_comm]

open scoped Matrix.Norms.Operator in
theorem exp_spinUpFock {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Matrix (Finset Γ) (Finset Γ) ℂ) :
    NormedSpace.exp (spinUpFock A) = spinUpFock (NormedSpace.exp A) := by
  let φ : Matrix (Finset Γ) (Finset Γ) ℂ →ₐ[ℂ] FockMat Γ :=
    { toFun := spinUpFock
      map_one' := spinUpFock_one
      map_mul' := fun A₁ A₂ ↦ (spinUpFock_mul A₁ A₂).symm
      map_zero' := by ext s t; simp [spinUpFock]
      map_add' := spinUpFock_add
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          spinUpFock_smul, spinUpFock_one] }
  exact (NormedSpace.map_exp φ φ.toLinearMap.continuous_of_finiteDimensional A).symm

open scoped Matrix.Norms.Operator in
theorem exp_spinDownFock {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (B : Matrix (Finset Γ) (Finset Γ) ℂ) :
    NormedSpace.exp (spinDownFock B) = spinDownFock (NormedSpace.exp B) := by
  let φ : Matrix (Finset Γ) (Finset Γ) ℂ →ₐ[ℂ] FockMat Γ :=
    { toFun := spinDownFock
      map_one' := spinDownFock_one
      map_mul' := fun B₁ B₂ ↦ (spinDownFock_mul B₁ B₂).symm
      map_zero' := by ext s t; simp [spinDownFock]
      map_add' := spinDownFock_add
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          spinDownFock_smul, spinDownFock_one] }
  exact (NormedSpace.map_exp φ φ.toLinearMap.continuous_of_finiteDimensional B).symm

private noncomputable def spinParitySign {Γ : Type*} [DecidableEq Γ] : FockMat Γ :=
  Matrix.diagonal fun s ↦ ((-1 : ℂ) ^ ((spinPairEquiv Γ).symm s).1.card)

private lemma spinParitySign_mul_self {Γ : Type*} [Fintype Γ] [DecidableEq Γ] :
    spinParitySign (Γ := Γ) * spinParitySign = 1 := by
  ext s t
  by_cases h : s = t
  · subst h
    simp [spinParitySign, Matrix.mul_diagonal, ← mul_pow]
  · simp [spinParitySign, Matrix.mul_diagonal, h]

private lemma spinParitySign_comm_spinDownFock {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (B : Matrix (Finset Γ) (Finset Γ) ℂ) :
    spinParitySign * spinDownFock B = spinDownFock B * spinParitySign := by
  ext s t
  simp only [spinParitySign, Matrix.diagonal_mul, Matrix.mul_diagonal, spinDownFock,
    Matrix.of_apply]
  by_cases h : ((spinPairEquiv Γ).symm s).1 = ((spinPairEquiv Γ).symm t).1
  · simp [h, mul_comm]
  · simp [h]

private lemma fockBasis_repr_smul_self {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (c : ℂ) (s t : Finset (SpinSite Γ)) :
    (fockBasis Γ).repr (c • fockBasis Γ t) s = if s = t then c else 0 := by
  rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : s = t <;> simp [h, eq_comm]

private lemma exterior_single_eq_ι_local {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (p : SpinSite Γ) :
    (singleParticleBasis Γ).ExteriorAlgebra {toLex p} =
      ExteriorAlgebra.ι ℂ (Pi.single p (1 : ℂ)) := by
  rw [ExteriorAlgebra.basis_apply_ofCard (singleParticleBasis Γ)
    (Finset.card_singleton (toLex p))]
  change ExteriorAlgebra.ιMulti ℂ 1
    (singleParticleBasis Γ ∘ Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofCard (Finset.card_singleton (toLex p)))) = _
  rw [ExteriorAlgebra.ιMulti_apply]
  have h1 : (List.ofFn fun i : Fin 1 ↦ ExteriorAlgebra.ι ℂ
      (singleParticleBasis Γ (Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.ofCard (Finset.card_singleton (toLex p))) i))).prod =
      ExteriorAlgebra.ι ℂ (singleParticleBasis Γ (toLex p)) := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    congr 2
    have hmem := Finset.orderEmbOfFin_mem ({toLex p} : Finset (Lex (SpinSite Γ)))
      (Finset.card_singleton (toLex p)) (0 : Fin 1)
    exact Finset.mem_singleton.mp hmem
  simpa [Function.comp_apply, singleParticleBasis_eq] using h1

private lemma createOp_fockBasis_mem_local {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (p : SpinSite Γ) (s : Finset (SpinSite Γ)) (hp : p ∈ s) :
    createOp p (fockBasis Γ s) = 0 := by
  rw [fockBasis_eq, Module.Basis.reindex_apply, createOp_eq, ← exterior_single_eq_ι_local]
  have hnd : ¬ Disjoint ({toLex p} : Finset (Lex (SpinSite Γ))) ((finsetLexEquiv Γ).symm s) := by
    rw [Finset.disjoint_singleton_left, not_not, mem_finsetLexEquiv_symm]
    exact hp
  exact ExteriorAlgebra.basis_mul_of_not_disjoint (singleParticleBasis Γ)
    ⟨{toLex p}, Finset.card_singleton _⟩ ⟨(finsetLexEquiv Γ).symm s, rfl⟩ hnd

private lemma createOp_fockBasis_notMem_local {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (p : SpinSite Γ) (s : Finset (SpinSite Γ)) (hp : p ∉ s) :
    ∃ ε : ℤˣ, createOp p (fockBasis Γ s) = (ε : ℂ) • fockBasis Γ (insert p s) := by
  have hdisj : Disjoint ({toLex p} : Finset (Lex (SpinSite Γ))) ((finsetLexEquiv Γ).symm s) := by
    rw [Finset.disjoint_singleton_left, mem_finsetLexEquiv_symm]; exact hp
  set t := (finsetLexEquiv Γ).symm s
  let σ : Set.powersetCard (Lex (SpinSite Γ)) 1 := ⟨{toLex p}, Finset.card_singleton _⟩
  let τ : Set.powersetCard (Lex (SpinSite Γ)) t.card := ⟨t, rfl⟩
  set ε : ℤˣ := (Set.powersetCard.permOfDisjoint (s := σ) (t := τ) hdisj).sign
  have hdisjEq : (Set.powersetCard.disjUnion (s := σ) (t := τ) hdisj).val =
      (finsetLexEquiv Γ).symm (insert p s) := by
    ext x
    simp [Set.powersetCard.disjUnion, σ, τ, t, finsetLexEquiv_symm_eq]
  refine ⟨ε, ?_⟩
  rw [fockBasis_eq, fockBasis_eq, Module.Basis.reindex_apply, Module.Basis.reindex_apply,
    createOp_eq, ← exterior_single_eq_ι_local]
  have hmul := ExteriorAlgebra.basis_mul_of_disjoint (singleParticleBasis Γ) σ τ hdisj
  rw [hdisjEq] at hmul
  simpa [σ, τ, ε, Units.smul_def, Int.cast_smul_eq_zsmul] using hmul

private lemma createMat_im_zero {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (p : SpinSite Γ) (s t : Finset (SpinSite Γ)) :
    (createMat p s t).im = 0 := by
  rw [createMat_eq, fockToMat_eq, LinearMap.toMatrixAlgEquiv_apply]
  change ((fockBasis Γ).repr (createOp p (fockBasis Γ t)) s).im = 0
  by_cases hp : p ∈ t
  · rw [createOp_fockBasis_mem_local p t hp, map_zero, Finsupp.zero_apply, Complex.zero_im]
  · obtain ⟨ε, hcr⟩ := createOp_fockBasis_notMem_local p t hp
    rw [hcr, fockBasis_repr_smul_self]
    by_cases hs : s = insert p t
    · simp only [hs, ↓reduceIte]
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    · simp [hs]

private lemma annihilMat_im_zero {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (p : SpinSite Γ) (s t : Finset (SpinSite Γ)) :
    (annihilMat p s t).im = 0 := by
  rw [annihilMat_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im,
    createMat_im_zero, neg_zero]

private lemma createMat_up_eq_spinUpFock {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (i : Γ) :
    createMat (.up, i) = spinUpFock (singleCreateMat i) := by
  ext s t
  obtain ⟨⟨u₁, d₁⟩, rfl⟩ := (spinPairEquiv Γ).surjective s
  obtain ⟨⟨u₂, d₂⟩, rfl⟩ := (spinPairEquiv Γ).surjective t
  simp only [spinUpFock, Matrix.of_apply, spinPairEquiv_apply, spinPairEquiv_symm_upSet_union,
    singleCreateMat]
  rw [createMat_eq, fockToMat_eq, LinearMap.toMatrixAlgEquiv_apply,
    LinearMap.toMatrixAlgEquiv_apply]
  change (fockBasis Γ).repr (createOp (.up, i) (fockBasis Γ (upSet u₂ ∪ downSet d₂)))
      (upSet u₁ ∪ downSet d₁) =
    if d₁ = d₂ then (fockBasis Γ).repr (createOp (.up, i) (fockBasis Γ (upSet u₂))) (upSet u₁)
    else 0
  rw [fockBasis_upSet_union_downSet]
  by_cases hi : i ∈ u₂
  · have hmem : (.up, i) ∈ upSet u₂ := (mem_upSet u₂ _).mpr ⟨rfl, hi⟩
    have hmem' : (.up, i) ∈ upSet u₂ ∪ downSet d₂ := Finset.mem_union_left _ hmem
    have h1 : createOp (.up, i) (fockBasis Γ (upSet u₂) * fockBasis Γ (downSet d₂)) = 0 := by
      rw [← fockBasis_upSet_union_downSet]; exact createOp_fockBasis_mem_local _ _ hmem'
    have h2 : createOp (.up, i) (fockBasis Γ (upSet u₂)) = 0 :=
      createOp_fockBasis_mem_local _ _ hmem
    simp [h1, h2]
  · have hnm : (.up, i) ∉ upSet u₂ := fun h ↦ hi ((mem_upSet u₂ _).mp h).2
    obtain ⟨ε, hcr⟩ := createOp_fockBasis_notMem_local (.up, i) (upSet u₂) hnm
    have hins : insert (.up, i) (upSet u₂) = upSet (insert i u₂) := by
      ext ⟨σ, j⟩; cases σ <;> simp [Finset.mem_insert]
    rw [hins] at hcr
    have hmul : createOp (.up, i) (fockBasis Γ (upSet u₂) * fockBasis Γ (downSet d₂)) =
        (ε : ℂ) • fockBasis Γ (upSet (insert i u₂) ∪ downSet d₂) := by
      change ExteriorAlgebra.ι ℂ (Pi.single (.up, i) (1 : ℂ)) *
          (fockBasis Γ (upSet u₂) * fockBasis Γ (downSet d₂)) = _
      rw [← mul_assoc]
      change createOp (.up, i) (fockBasis Γ (upSet u₂)) * fockBasis Γ (downSet d₂) = _
      rw [hcr, smul_mul_assoc, fockBasis_upSet_union_downSet]
    rw [hmul, hcr, fockBasis_repr_smul_self, fockBasis_repr_smul_self]
    have heq : (upSet u₁ ∪ downSet d₁ = upSet (insert i u₂) ∪ downSet d₂) ↔
        (d₁ = d₂ ∧ upSet u₁ = upSet (insert i u₂)) := by
      constructor
      · intro h
        have h1 : d₁ = d₂ := by
          ext j; have := congrArg (fun S : Finset (SpinSite Γ) ↦ (.down, j) ∈ S) h
          simpa using this
        have h2 : u₁ = insert i u₂ := by
          ext j; have := congrArg (fun S : Finset (SpinSite Γ) ↦ (.up, j) ∈ S) h
          simpa using this
        exact ⟨h1, by rw [h2]⟩
      · rintro ⟨rfl, h⟩; rw [h]
    by_cases hd : d₁ = d₂
    · simp only [hd, ↓reduceIte]
      exact if_congr (by simpa [hd] using heq) rfl rfl
    · simp [heq, hd]

private lemma annihilMat_up_eq_spinUpFock {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (i : Γ) :
    annihilMat (.up, i) = spinUpFock (singleAnnihilMat i) := by
  ext s t
  rw [annihilMat_eq_conjTranspose, Matrix.conjTranspose_apply, createMat_up_eq_spinUpFock]
  simp only [spinUpFock, singleAnnihilMat, Matrix.of_apply, annihilMat_eq_conjTranspose,
    Matrix.conjTranspose_apply]
  by_cases h : ((spinPairEquiv Γ).symm t).2 = ((spinPairEquiv Γ).symm s).2
  · simp only [← h, ↓reduceIte, singleCreateMat, Matrix.of_apply]
  · simp [h, Ne.symm h]

private lemma createMat_down_eq_spinParity_mul {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (i : Γ) :
    createMat (.down, i) = spinParitySign * spinDownFock (singleCreateMat i) := by
  ext s t
  obtain ⟨⟨u₁, d₁⟩, rfl⟩ := (spinPairEquiv Γ).surjective s
  obtain ⟨⟨u₂, d₂⟩, rfl⟩ := (spinPairEquiv Γ).surjective t
  rw [spinParitySign, Matrix.diagonal_mul]
  simp only [Matrix.of_apply, spinPairEquiv_apply, spinPairEquiv_symm_upSet_union, spinDownFock,
    singleCreateMat]
  rw [createMat_eq (.down, i), createMat_eq (.up, i), fockToMat_eq, fockToMat_eq,
    LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrixAlgEquiv_apply]
  change (fockBasis Γ).repr (createOp (.down, i) (fockBasis Γ (upSet u₂ ∪ downSet d₂)))
      (upSet u₁ ∪ downSet d₁) =
    ((-1 : ℂ) ^ u₁.card) * (if u₁ = u₂ then
      (fockBasis Γ).repr (createOp (.up, i) (fockBasis Γ (upSet d₂))) (upSet d₁) else 0)
  have hcomm : createOp (.down, i) (fockBasis Γ (upSet u₂) * fockBasis Γ (downSet d₂)) =
      ((-1 : ℂ) ^ u₂.card) •
        (fockBasis Γ (upSet u₂) * createOp (.down, i) (fockBasis Γ (downSet d₂))) := by
    rw [fockBasis_eq_lexSort_prod (upSet u₂)]
    set l := lexSort ((finsetLexEquiv Γ).symm (upSet u₂))
    have hlen : l.length = u₂.card := by simp [l, lexSort, finsetLexEquiv_symm_eq, upSet]
    rw [← hlen]
    have hanti : ∀ (v : SpinSite Γ → ℂ),
        (ExteriorAlgebra.ι ℂ (Pi.single (.down, i) (1 : ℂ)) * ExteriorAlgebra.ι ℂ v) =
          -(ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ (Pi.single (.down, i) (1 : ℂ))) := by
      intro v
      exact eq_neg_of_add_eq_zero_left (by
        have h := ExteriorAlgebra.ι_sq_zero (R := ℂ) (Pi.single (.down, i) (1 : ℂ) + v)
        rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero,
          ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
        exact h)
    have hind : ∀ (ls : List (Lex (SpinSite Γ))) (Y : FockSpace Γ),
        createOp (.down, i)
            ((ls.map fun x ↦ ExteriorAlgebra.ι ℂ (Pi.single (ofLex x) (1 : ℂ))).prod * Y) =
          ((-1 : ℂ) ^ ls.length) •
            ((ls.map fun x ↦ ExteriorAlgebra.ι ℂ (Pi.single (ofLex x) (1 : ℂ))).prod *
              createOp (.down, i) Y) := by
      intro ls Y
      induction ls with
      | nil => simp [createOp_eq]
      | cons x xs ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, createOp_eq,
          mul_assoc] at ih ⊢
        conv_lhs => rw [← mul_assoc, hanti]
        rw [neg_mul, mul_assoc, ih, mul_smul_comm, ← neg_smul, pow_succ', neg_one_mul]
    exact hind l (fockBasis Γ (downSet d₂))
  by_cases hi : i ∈ d₂
  · have hmem : (.down, i) ∈ upSet u₂ ∪ downSet d₂ :=
      Finset.mem_union_right _ ((mem_downSet d₂ _).mpr ⟨rfl, hi⟩)
    have hmem' : (.up, i) ∈ upSet d₂ := (mem_upSet d₂ _).mpr ⟨rfl, hi⟩
    rw [createOp_fockBasis_mem_local _ _ hmem, createOp_fockBasis_mem_local _ _ hmem', map_zero,
      Finsupp.zero_apply]
    simp
  · have hnm : (.up, i) ∉ upSet d₂ := fun h ↦ hi ((mem_upSet d₂ _).mp h).2
    obtain ⟨ε, hcr⟩ := createOp_fockBasis_notMem_local (.up, i) (upSet d₂) hnm
    have hins_u : insert (.up, i) (upSet d₂) = upSet (insert i d₂) := by
      ext ⟨σ, j⟩; cases σ <;> simp [Finset.mem_insert]
    rw [hins_u] at hcr
    have hcr_dn : createOp (.down, i) (fockBasis Γ (downSet d₂)) =
        (ε : ℂ) • fockBasis Γ (downSet (insert i d₂)) := by
      have hs := congrArg (spinSwapAlg Γ) hcr
      rw [spinSwapAlg_createOp, Spin.flip_up, spinSwapAlg_fockBasis_upSet, map_smul,
        spinSwapAlg_fockBasis_upSet] at hs
      exact hs
    rw [fockBasis_upSet_union_downSet, hcomm, hcr_dn, mul_smul_comm, smul_smul,
      ← fockBasis_upSet_union_downSet, fockBasis_repr_smul_self, hcr, fockBasis_repr_smul_self]
    have heq : (upSet u₁ ∪ downSet d₁ = upSet u₂ ∪ downSet (insert i d₂)) ↔
        (u₁ = u₂ ∧ upSet d₁ = upSet (insert i d₂)) := by
      constructor
      · intro h
        have h1 : u₁ = u₂ := by
          ext j; have := congrArg (fun S : Finset (SpinSite Γ) ↦ (.up, j) ∈ S) h
          simpa using this
        have h2 : d₁ = insert i d₂ := by
          ext j; have := congrArg (fun S : Finset (SpinSite Γ) ↦ (.down, j) ∈ S) h
          simpa using this
        exact ⟨h1, by rw [h2]⟩
      · rintro ⟨rfl, h⟩
        have h2 : d₁ = insert i d₂ := by
          ext j; have := congrArg (fun S : Finset (SpinSite Γ) ↦ (.up, j) ∈ S) h
          simpa using this
        rw [h2]
    by_cases hu : u₁ = u₂
    · subst hu; simp [heq, mul_comm]
    · simp [hu, heq]

private lemma annihilMat_down_eq_spinParity_mul {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (i : Γ) :
    annihilMat (.down, i) = spinParitySign * spinDownFock (singleAnnihilMat i) := by
  ext s t
  rw [annihilMat_eq_conjTranspose, Matrix.conjTranspose_apply, createMat_down_eq_spinParity_mul,
    spinParitySign_comm_spinDownFock, spinParitySign, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [spinDownFock, singleAnnihilMat, singleCreateMat, Matrix.of_apply,
    annihilMat_eq_conjTranspose, Matrix.conjTranspose_apply]
  by_cases h : ((spinPairEquiv Γ).symm s).1 = ((spinPairEquiv Γ).symm t).1
  · simp only [h, ↓reduceIte, star_mul', star_pow, star_neg, star_one]; ring
  · have h' : ((spinPairEquiv Γ).symm t).1 ≠ ((spinPairEquiv Γ).symm s).1 := fun e ↦ h e.symm
    simp [h, h']

/-- Single-spin Fock-space matrix generator for $i\,a_{i\sigma} b_{j\sigma}$. -/
noncomputable def singleRealAB {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (i j : Γ) :
    Matrix (Finset Γ) (Finset Γ) ℂ :=
  singleAnnihilMat i * singleAnnihilMat j - singleAnnihilMat i * singleCreateMat j +
    singleCreateMat i * singleAnnihilMat j - singleCreateMat i * singleCreateMat j

theorem singleRealAB_im_zero {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (i j : Γ)
    (u₁ u₂ : Finset Γ) : (singleRealAB i j u₁ u₂).im = 0 := by
  have him : ∀ A B : Matrix (Finset Γ) (Finset Γ) ℂ,
      (∀ x y, (A x y).im = 0) → (∀ x y, (B x y).im = 0) → ∀ x y, ((A * B) x y).im = 0 := by
    intro A B hA hB x y
    simp only [Matrix.mul_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    simp [Complex.mul_im, hA x z, hB z y]
  have hsc (k : Γ) (x y : Finset Γ) : (singleCreateMat k x y).im = 0 := createMat_im_zero _ _ _
  have hsa (k : Γ) (x y : Finset Γ) : (singleAnnihilMat k x y).im = 0 := annihilMat_im_zero _ _ _
  simp only [singleRealAB, Matrix.sub_apply, Matrix.add_apply, Complex.sub_im, Complex.add_im]
  rw [him _ _ (hsa i) (hsa j), him _ _ (hsa i) (hsc j), him _ _ (hsc i) (hsa j),
    him _ _ (hsc i) (hsc j)]
  ring

private lemma I_mul_majoranaA_mul_majoranaB_realAB {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (p q : SpinSite Γ) :
    Complex.I • (majoranaA p * majoranaB q) =
      annihilMat p * annihilMat q - annihilMat p * createMat q +
      createMat p * annihilMat q - createMat p * createMat q := by
  have hcr : createMat q * createMat p = -(createMat p * createMat q) :=
    eq_neg_of_add_eq_zero_left (createMat_anticomm q p)
  have hca : createMat q * annihilMat p =
      (if p = q then (1 : FockMat Γ) else 0) - annihilMat p * createMat q :=
    eq_sub_of_add_eq' (annihilMat_createMat_anticomm p q)
  rw [I_mul_majoranaA_mul_majoranaB, hcr, hca]
  abel

theorem I_mul_majoranaAB_up {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (i j : Γ) :
    Complex.I • (majoranaA (.up, i) * majoranaB (.up, j)) = spinUpFock (singleRealAB i j) := by
  rw [I_mul_majoranaA_mul_majoranaB_realAB, createMat_up_eq_spinUpFock,
    createMat_up_eq_spinUpFock, annihilMat_up_eq_spinUpFock, annihilMat_up_eq_spinUpFock,
    spinUpFock_mul, spinUpFock_mul, spinUpFock_mul, spinUpFock_mul,
    ← spinUpFock_sub, ← spinUpFock_add, ← spinUpFock_sub]
  rfl

theorem I_mul_majoranaAB_down {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (i j : Γ) :
    Complex.I • (majoranaA (.down, i) * majoranaB (.down, j)) =
      spinDownFock (singleRealAB i j) := by
  have hmul : ∀ A B : Matrix (Finset Γ) (Finset Γ) ℂ,
      (spinParitySign * spinDownFock A) * (spinParitySign * spinDownFock B) =
        spinDownFock (A * B) := fun A B ↦ by
    calc (spinParitySign * spinDownFock A) * (spinParitySign * spinDownFock B)
        = spinParitySign * (spinDownFock A * spinParitySign) * spinDownFock B := by
          simp only [Matrix.mul_assoc]
      _ = (spinParitySign * spinParitySign) * (spinDownFock A * spinDownFock B) := by
          rw [← spinParitySign_comm_spinDownFock A]; simp only [Matrix.mul_assoc]
      _ = spinDownFock (A * B) := by
          rw [spinParitySign_mul_self, Matrix.one_mul, spinDownFock_mul]
  rw [I_mul_majoranaA_mul_majoranaB_realAB, createMat_down_eq_spinParity_mul,
    createMat_down_eq_spinParity_mul, annihilMat_down_eq_spinParity_mul,
    annihilMat_down_eq_spinParity_mul, hmul, hmul, hmul, hmul,
    ← spinDownFock_sub, ← spinDownFock_add, ← spinDownFock_sub]
  rfl

theorem majoranaAB_up_eq {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (i j : Γ) :
    majoranaA (.up, i) * majoranaB (.up, j) =
      spinUpFock ((-Complex.I) • singleRealAB i j) := by
  rw [spinUpFock_smul, ← I_mul_majoranaAB_up, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
    one_smul]

theorem majoranaAB_down_eq {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (i j : Γ) :
    majoranaA (.down, i) * majoranaB (.down, j) =
      spinDownFock ((-Complex.I) • singleRealAB i j) := by
  rw [spinDownFock_smul, ← I_mul_majoranaAB_down, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
    one_smul]

end SpinFactorization

section HadamardAndShiba

private noncomputable def hadamardLin (Γ : Type*) : (SpinSite Γ → ℂ) →ₗ[ℂ] (SpinSite Γ → ℂ) where
  toFun v p :=
    let c : ℂ := (1 / Real.sqrt 2 : ℂ)
    match p.1 with
    | .up => c * (v (.up, p.2) + v (.down, p.2))
    | .down => c * (v (.up, p.2) - v (.down, p.2))
  map_add' x y := by ext ⟨σ, j⟩; cases σ <;> simp <;> ring
  map_smul' r x := by ext ⟨σ, j⟩; cases σ <;> simp <;> ring

private noncomputable def hadamardAlg (Γ : Type*) : FockSpace Γ →ₐ[ℂ] FockSpace Γ :=
  ExteriorAlgebra.lift ℂ
    ⟨(ExteriorAlgebra.ι ℂ).comp (hadamardLin Γ), fun _ ↦ ExteriorAlgebra.ι_sq_zero _⟩

private lemma hadamardAlg_iota {Γ : Type*} (v : SpinSite Γ → ℂ) :
    hadamardAlg Γ (ExteriorAlgebra.ι ℂ v) = ExteriorAlgebra.ι ℂ (hadamardLin Γ v) :=
  ExteriorAlgebra.lift_ι_apply ℂ _ _ v

private lemma hadamardLin_invol {Γ : Type*} (v : SpinSite Γ → ℂ) :
    hadamardLin Γ (hadamardLin Γ v) = v := by
  ext ⟨σ, j⟩
  have hc : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
    rw [one_div_mul_one_div, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  cases σ <;> simp only [hadamardLin]
  · calc (1 / (Real.sqrt 2 : ℂ)) *
        ((1 / (Real.sqrt 2 : ℂ)) * (v (.up, j) + v (.down, j)) +
         (1 / (Real.sqrt 2 : ℂ)) * (v (.up, j) - v (.down, j)))
        = ((1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))) *
          ((v (.up, j) + v (.down, j)) + (v (.up, j) - v (.down, j))) := by ring
      _ = v (.up, j) := by rw [hc]; ring
  · calc (1 / (Real.sqrt 2 : ℂ)) *
        ((1 / (Real.sqrt 2 : ℂ)) * (v (.up, j) + v (.down, j)) -
         (1 / (Real.sqrt 2 : ℂ)) * (v (.up, j) - v (.down, j)))
        = ((1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))) *
          ((v (.up, j) + v (.down, j)) - (v (.up, j) - v (.down, j))) := by ring
      _ = v (.down, j) := by rw [hc]; ring

private lemma hadamardAlg_invol {Γ : Type*} (x : FockSpace Γ) :
    hadamardAlg Γ (hadamardAlg Γ x) = x := by
  change (hadamardAlg Γ).comp (hadamardAlg Γ) x = AlgHom.id ℂ (FockSpace Γ) x
  congr 1
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext; intro v
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.comp_apply, AlgHom.coe_id, id_eq, hadamardAlg_iota, hadamardLin_invol]

private lemma hadamardLin_single {Γ : Type*} [DecidableEq Γ] (σ : Spin) (j : Γ) :
    hadamardLin Γ (Pi.single (σ, j) (1 : ℂ)) =
      match σ with
      | .up => (1 / Real.sqrt 2 : ℂ) • (Pi.single (.up, j) 1 + Pi.single (.down, j) 1)
      | .down => (1 / Real.sqrt 2 : ℂ) • (Pi.single (.up, j) 1 - Pi.single (.down, j) 1) := by
  ext ⟨τ, k⟩
  cases σ <;> cases τ <;> by_cases h : k = j <;> simp [hadamardLin, h]

private lemma hadamardLin_proj_comp {Γ : Type*} (σ : Spin) (j : Γ) :
    (LinearMap.proj (σ, j) : (SpinSite Γ → ℂ) →ₗ[ℂ] ℂ).comp (hadamardLin Γ) =
      match σ with
      | .up => (1 / Real.sqrt 2 : ℂ) • (LinearMap.proj (.up, j) + LinearMap.proj (.down, j))
      | .down => (1 / Real.sqrt 2 : ℂ) • (LinearMap.proj (.up, j) - LinearMap.proj (.down, j)) := by
  ext v; cases σ <;> simp [hadamardLin]; ring

private lemma contractLeft_mul_local {M : Type*} [AddCommGroup M] [Module ℂ M]
    (d : Module.Dual ℂ M) (a b : CliffordAlgebra (0 : QuadraticForm ℂ M)) :
    CliffordAlgebra.contractLeft d (a * b) =
      CliffordAlgebra.contractLeft d a * b +
        CliffordAlgebra.involute a * CliffordAlgebra.contractLeft d b := by
  induction a using CliffordAlgebra.induction generalizing b with
  | algebraMap c =>
    rw [CliffordAlgebra.contractLeft_algebraMap, zero_mul, zero_add, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, map_smul]
  | ι v =>
    rw [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, CliffordAlgebra.involute_ι,
      neg_mul, sub_eq_add_neg]
  | add x y hx hy =>
    simp only [add_mul, map_add, hx, hy]; abel
  | mul x y hx hy =>
    rw [mul_assoc, hx, hy, hx, map_mul, mul_add]
    simp only [add_mul, mul_assoc]; abel

/-- Unitary spin Hadamard involution on Fock space mapping channel-2 operators to channel-1. -/
noncomputable def hadamardUnitary {Γ : Type*} [Fintype Γ] [LinearOrder Γ] : FockMat Γ :=
  fockToMat (hadamardAlg Γ).toLinearMap

theorem hadamardUnitary_mul_self {Γ : Type*} [Fintype Γ] [LinearOrder Γ] :
    hadamardUnitary (Γ := Γ) * hadamardUnitary = 1 := by
  rw [hadamardUnitary, ← map_mul]
  have hid : (hadamardAlg Γ).toLinearMap * (hadamardAlg Γ).toLinearMap = 1 := by
    apply LinearMap.ext; intro x; exact hadamardAlg_invol x
  rw [hid, map_one]

private lemma hadamardUnitary_conj_createMat {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (j : Γ) :
    hadamardUnitary * createMat (.up, j) * hadamardUnitary =
      (1 / Real.sqrt 2 : ℂ) • (createMat (.up, j) + createMat (.down, j)) ∧
    hadamardUnitary * createMat (.down, j) * hadamardUnitary =
      (1 / Real.sqrt 2 : ℂ) • (createMat (.up, j) - createMat (.down, j)) := by
  have hlin (σ : Spin) :
      (hadamardAlg Γ).toLinearMap * createOp (σ, j) * (hadamardAlg Γ).toLinearMap =
        match σ with
        | .up => (1 / Real.sqrt 2 : ℂ) • (createOp (.up, j) + createOp (.down, j))
        | .down => (1 / Real.sqrt 2 : ℂ) • (createOp (.up, j) - createOp (.down, j)) := by
    apply LinearMap.ext; intro x
    change hadamardAlg Γ (ExteriorAlgebra.ι ℂ (Pi.single (σ, j) 1) * hadamardAlg Γ x) = _
    rw [map_mul, hadamardAlg_iota, hadamardAlg_invol, hadamardLin_single]
    cases σ <;> simp [createOp_eq, add_mul, sub_mul]
  constructor
  · simpa [hadamardUnitary, createMat_eq, ← map_mul, ← map_add, ← map_smul] using
      congrArg fockToMat (hlin .up)
  · simpa [hadamardUnitary, createMat_eq, ← map_mul, ← map_sub, ← map_smul] using
      congrArg fockToMat (hlin .down)

private lemma hadamardUnitary_conj_annihilMat {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (j : Γ) :
    hadamardUnitary * annihilMat (.up, j) * hadamardUnitary =
      (1 / Real.sqrt 2 : ℂ) • (annihilMat (.up, j) + annihilMat (.down, j)) ∧
    hadamardUnitary * annihilMat (.down, j) * hadamardUnitary =
      (1 / Real.sqrt 2 : ℂ) • (annihilMat (.up, j) - annihilMat (.down, j)) := by
  have hlin (σ : Spin) :
      (hadamardAlg Γ).toLinearMap * annihilOp (σ, j) * (hadamardAlg Γ).toLinearMap =
        match σ with
        | .up => (1 / Real.sqrt 2 : ℂ) • (annihilOp (.up, j) + annihilOp (.down, j))
        | .down => (1 / Real.sqrt 2 : ℂ) • (annihilOp (.up, j) - annihilOp (.down, j)) := by
    have hmain : ∀ x : FockSpace Γ,
        hadamardAlg Γ (annihilOp (σ, j) (hadamardAlg Γ x)) =
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (SpinSite Γ → ℂ)))
            ((LinearMap.proj (σ, j)).comp (hadamardLin Γ)) x := by
      intro x
      induction x using CliffordAlgebra.induction with
      | algebraMap c => simp [annihilOp_eq, Algebra.algebraMap_eq_smul_one]
      | ι v =>
        change hadamardAlg Γ (CliffordAlgebra.contractLeft (LinearMap.proj (σ, j))
            (hadamardAlg Γ (ExteriorAlgebra.ι ℂ v))) = _
        rw [hadamardAlg_iota, ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι,
          CliffordAlgebra.contractLeft_ι, LinearMap.comp_apply, AlgHom.commutes]
      | add x y hx hy => simp [map_add, hx, hy]
      | mul x y hx hy =>
        have hinv : ∀ a : FockSpace Γ,
            hadamardAlg Γ (CliffordAlgebra.involute a) =
              CliffordAlgebra.involute (hadamardAlg Γ a) := by
          intro a
          induction a using CliffordAlgebra.induction with
          | algebraMap c => simp
          | ι v =>
            change hadamardAlg Γ (CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ v)) = _
            rw [CliffordAlgebra.involute_ι, map_neg, hadamardAlg_iota]
            exact (CliffordAlgebra.involute_ι _).symm
          | add a b ha hb => simp [map_add, ha, hb]
          | mul a b ha hb => simp [map_mul, ha, hb]
        rw [annihilOp_eq, map_mul, contractLeft_mul_local, map_add, map_mul, map_mul]
        change hadamardAlg Γ (annihilOp (σ, j) (hadamardAlg Γ x)) *
            hadamardAlg Γ (hadamardAlg Γ y) +
          hadamardAlg Γ (CliffordAlgebra.involute (hadamardAlg Γ x)) *
            hadamardAlg Γ (annihilOp (σ, j) (hadamardAlg Γ y)) = _
        rw [hx, hy, hinv, hadamardAlg_invol, hadamardAlg_invol, contractLeft_mul_local]
    apply LinearMap.ext; intro x
    change hadamardAlg Γ (annihilOp (σ, j) (hadamardAlg Γ x)) = _
    rw [hmain x, hadamardLin_proj_comp]
    cases σ <;> simp [annihilOp_eq]
  constructor
  · simpa [hadamardUnitary, annihilMat_eq, ← map_mul, ← map_add, ← map_smul] using
      congrArg fockToMat (hlin .up)
  · simpa [hadamardUnitary, annihilMat_eq, ← map_mul, ← map_sub, ← map_smul] using
      congrArg fockToMat (hlin .down)

private lemma hadamardUnitary_conj_majorana {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (j : Γ) :
    (hadamardUnitary * majoranaA (.up, j) * hadamardUnitary =
        (1 / Real.sqrt 2 : ℂ) • (majoranaA (.up, j) + majoranaA (.down, j))) ∧
    (hadamardUnitary * majoranaA (.down, j) * hadamardUnitary =
        (1 / Real.sqrt 2 : ℂ) • (majoranaA (.up, j) - majoranaA (.down, j))) ∧
    (hadamardUnitary * majoranaB (.up, j) * hadamardUnitary =
        (1 / Real.sqrt 2 : ℂ) • (majoranaB (.up, j) + majoranaB (.down, j))) ∧
    (hadamardUnitary * majoranaB (.down, j) * hadamardUnitary =
        (1 / Real.sqrt 2 : ℂ) • (majoranaB (.up, j) - majoranaB (.down, j))) := by
  have hc := hadamardUnitary_conj_createMat (Γ := Γ) j
  have ha := hadamardUnitary_conj_annihilMat (Γ := Γ) j
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [majoranaA_eq, Matrix.mul_add, Matrix.add_mul, hc.1, ha.1, ← smul_add]
    congr 1; abel
  · simp only [majoranaA_eq, Matrix.mul_add, Matrix.add_mul, hc.2, ha.2, ← smul_add]
    congr 1; abel
  · simp only [majoranaB_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      hc.1, ha.1, ← smul_sub]
    ext a b; simp; ring
  · simp only [majoranaB_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      hc.2, ha.2, ← smul_sub]
    ext a b; simp; ring

theorem hadamardUnitary_conj_hubbardH0 {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ : ℝ) :
    hadamardUnitary * hubbardH0 ε μ 0 0 * hadamardUnitary = hubbardH0 ε μ 0 0 := by
  have hsum (i j : Γ) :
      hadamardUnitary *
          (majoranaA (.up, i) * majoranaB (.up, j) +
            majoranaA (.down, i) * majoranaB (.down, j)) *
          hadamardUnitary =
        majoranaA (.up, i) * majoranaB (.up, j) +
          majoranaA (.down, i) * majoranaB (.down, j) := by
    have hi := hadamardUnitary_conj_majorana (Γ := Γ) i
    have hj := hadamardUnitary_conj_majorana (Γ := Γ) j
    have hconj_mul (X Y : FockMat Γ) :
        hadamardUnitary * (X * Y) * hadamardUnitary =
          (hadamardUnitary * X * hadamardUnitary) * (hadamardUnitary * Y * hadamardUnitary) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc hadamardUnitary hadamardUnitary,
        hadamardUnitary_mul_self, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.add_mul, hconj_mul, hconj_mul, hi.1, hi.2.1, hj.2.2.1, hj.2.2.2,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    have hc : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
      rw [one_div_mul_one_div, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [hc, ← smul_add]
    ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, smul_eq_mul]
    ring
  rw [show hubbardH0 (Γ := Γ) ε μ 0 0 = (Complex.I / 2) • ∑ i : Γ, ∑ j : Γ,
      ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
        (majoranaA (.up, i) * majoranaB (.up, j) +
          majoranaA (.down, i) * majoranaB (.down, j)) from by simp [hubbardH0_eq]]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, hsum]

theorem hadamardUnitary_conj_hsSiteOp2_one {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (j : Γ) :
    hadamardUnitary * hsSiteOp2 1 j * hadamardUnitary = hsSiteOp1 1 j := by
  have h := hadamardUnitary_conj_majorana (Γ := Γ) j
  have hconj_mul (X Y : FockMat Γ) :
      hadamardUnitary * (X * Y) * hadamardUnitary =
        (hadamardUnitary * X * hadamardUnitary) * (hadamardUnitary * Y * hadamardUnitary) := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc hadamardUnitary hadamardUnitary,
      hadamardUnitary_mul_self, Matrix.one_mul]
  have hc : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
    rw [one_div_mul_one_div, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [show hsSiteOp2 (Γ := Γ) 1 j = majoranaA (.up, j) * majoranaB (.down, j) +
      majoranaA (.down, j) * majoranaB (.up, j) from by simp [hsSiteOp2_eq],
    show hsSiteOp1 (Γ := Γ) 1 j = majoranaA (.up, j) * majoranaB (.up, j) -
      majoranaA (.down, j) * majoranaB (.down, j) from by simp [hsSiteOp1_eq]]
  rw [Matrix.mul_add, Matrix.add_mul, hconj_mul, hconj_mul, h.1, h.2.1, h.2.2.1, h.2.2.2,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    hc, ← smul_add]
  ext a b
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, smul_eq_mul]
  ring

private lemma flipOp_conj_mul {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (S : Finset (MajoranaIdx Γ)) (A B : FockMat Γ) :
    majoranaFlipOp S * (A * B) * (majoranaFlipOp S)⁻¹ =
      (majoranaFlipOp S * A * (majoranaFlipOp S)⁻¹) *
        (majoranaFlipOp S * B * (majoranaFlipOp S)⁻¹) := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (majoranaFlipOp S)⁻¹ (majoranaFlipOp S),
    inv_mul_majoranaFlipOp, Matrix.one_mul]

theorem shibaUnitary_conj_hsSiteOp1 {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) (ε₁ : ℝ) (j : Γ) :
    shibaUnitary P * hsSiteOp1 ε₁ j * (shibaUnitary P)⁻¹ = hsSiteOp1 (-ε₁) j := by
  have hup : shibaUnitary P * (majoranaA (.up, j) * majoranaB (.up, j)) * (shibaUnitary P)⁻¹ =
      majoranaA (.up, j) * majoranaB (.up, j) := by
    rw [shibaUnitary_def, flipOp_conj_mul, ← majoranaOp_zero, ← majoranaOp_one,
      majoranaFlipOp_conj_majoranaOp, majoranaFlipOp_conj_majoranaOp]; simp
  have hdn : shibaUnitary P * (majoranaA (.down, j) * majoranaB (.down, j)) *
      (shibaUnitary P)⁻¹ = -(majoranaA (.down, j) * majoranaB (.down, j)) := by
    rw [shibaUnitary_def, flipOp_conj_mul, ← majoranaOp_zero, ← majoranaOp_one,
      majoranaFlipOp_conj_majoranaOp, majoranaFlipOp_conj_majoranaOp]
    classical by_cases hj : P.isA j <;> simp [hj]
  simp only [hsSiteOp1_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hup,
    hdn, smul_neg, sub_neg_eq_add, Complex.ofReal_neg, neg_smul]

theorem shibaUnitary_conj_hsSiteOp2_neg {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) (j : Γ) :
    shibaUnitary P * hsSiteOp2 (-1) j * (shibaUnitary P)⁻¹ =
      ((by classical exact if P.isA j then (-1 : ℂ) else 1 : ℂ) • hsSiteOp2 1 j) := by
  classical
  have h1 : shibaUnitary P * (majoranaA (.up, j) * majoranaB (.down, j)) *
      (shibaUnitary P)⁻¹ =
      (if P.isA j then (-1 : ℂ) else 1) • (majoranaA (.up, j) * majoranaB (.down, j)) := by
    rw [shibaUnitary_def, flipOp_conj_mul, ← majoranaOp_zero, ← majoranaOp_one,
      majoranaFlipOp_conj_majoranaOp, majoranaFlipOp_conj_majoranaOp]
    by_cases hj : P.isA j <;> simp [hj]
  have h2 : shibaUnitary P * (majoranaA (.down, j) * majoranaB (.up, j)) *
      (shibaUnitary P)⁻¹ =
      (if P.isA j then (1 : ℂ) else -1) • (majoranaA (.down, j) * majoranaB (.up, j)) := by
    rw [shibaUnitary_def, flipOp_conj_mul, ← majoranaOp_zero, ← majoranaOp_one,
      majoranaFlipOp_conj_majoranaOp, majoranaFlipOp_conj_majoranaOp]
    by_cases hj : P.isA j <;> simp [hj]
  simp only [hsSiteOp2_eq, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, h1, h2]
  split_ifs with hj <;> simp

theorem fock_list_prod_conj {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (U Uinv : FockMat Γ)
    (h1 : U * Uinv = 1) (h2 : Uinv * U = 1) :
    ∀ l : List (FockMat Γ), U * l.prod * Uinv = (l.map fun X ↦ U * X * Uinv).prod
  | [] => by simp [h1]
  | X :: xs => by
    simp only [List.prod_cons, List.map_cons]
    calc U * (X * xs.prod) * Uinv
        = (U * X * Uinv) * (U * xs.prod * Uinv) := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uinv U, h2, Matrix.one_mul]
      _ = (U * X * Uinv) * (xs.map fun Y ↦ U * Y * Uinv).prod := by
          rw [fock_list_prod_conj U Uinv h1 h2 xs]

theorem spinSplit_exp_list_trace_nonneg {Γ : Type*} [Fintype Γ] [DecidableEq Γ] :
    ∀ (pairs : List (Matrix (Finset Γ) (Finset Γ) ℂ × Matrix (Finset Γ) (Finset Γ) ℂ)),
      ((∀ p ∈ pairs, p.2 = p.1 ∧ ∀ u v, (p.1 u v).im = 0) ∨
        (∀ p ∈ pairs, p.2 = p.1.map star)) →
      let W := (pairs.map fun p ↦ NormedSpace.exp (spinUpFock p.1 + spinDownFock p.2)).prod
      (Matrix.trace W).im = 0 ∧ 0 ≤ (Matrix.trace W).re := by
  have hexp_real : ∀ M : Matrix (Finset Γ) (Finset Γ) ℂ,
      (∀ u v, (M u v).im = 0) → ∀ u v, ((NormedSpace.exp M) u v).im = 0 := by
    intro M hM u v
    have hst : M.map star = M := by
      ext a b; exact Complex.conj_eq_iff_im.mpr (hM a b)
    have h2 : (NormedSpace.exp M).map star = NormedSpace.exp M := by
      rw [exp_map_star_aux, hst]
    exact Complex.conj_eq_iff_im.mp (congr_fun (congr_fun h2 u) v)
  have hprod_pair : ∀ (pairs : List (Matrix (Finset Γ) (Finset Γ) ℂ ×
      Matrix (Finset Γ) (Finset Γ) ℂ)),
      (pairs.map fun p ↦ NormedSpace.exp (spinUpFock p.1 + spinDownFock p.2)).prod =
        spinUpFock (pairs.map fun p ↦ NormedSpace.exp p.1).prod *
        spinDownFock (pairs.map fun p ↦ NormedSpace.exp p.2).prod := by
    intro pairs
    induction pairs with
    | nil => simp [spinUpFock_one, spinDownFock_one]
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      rw [Matrix.exp_add_of_commute _ _ (spinUpFock_comm_spinDownFock p.1 p.2),
        exp_spinUpFock, exp_spinDownFock]
      calc (spinUpFock (NormedSpace.exp p.1) * spinDownFock (NormedSpace.exp p.2)) *
            (spinUpFock (ps.map fun q ↦ NormedSpace.exp q.1).prod *
             spinDownFock (ps.map fun q ↦ NormedSpace.exp q.2).prod)
          = spinUpFock (NormedSpace.exp p.1) *
              (spinDownFock (NormedSpace.exp p.2) *
               spinUpFock (ps.map fun q ↦ NormedSpace.exp q.1).prod) *
              spinDownFock (ps.map fun q ↦ NormedSpace.exp q.2).prod := by
            simp only [Matrix.mul_assoc]
        _ = (spinUpFock (NormedSpace.exp p.1) *
              spinUpFock (ps.map fun q ↦ NormedSpace.exp q.1).prod) *
              (spinDownFock (NormedSpace.exp p.2) *
               spinDownFock (ps.map fun q ↦ NormedSpace.exp q.2).prod) := by
            rw [← (spinUpFock_comm_spinDownFock _ _).eq]
            simp only [Matrix.mul_assoc]
        _ = spinUpFock (NormedSpace.exp p.1 * (ps.map fun q ↦ NormedSpace.exp q.1).prod) *
              spinDownFock (NormedSpace.exp p.2 * (ps.map fun q ↦ NormedSpace.exp q.2).prod) := by
            rw [spinUpFock_mul, spinDownFock_mul]
  intro pairs hrel
  dsimp only
  rw [hprod_pair pairs, trace_spinUpFock_mul_spinDownFock]
  set A := (pairs.map fun p ↦ NormedSpace.exp p.1).prod
  set B := (pairs.map fun p ↦ NormedSpace.exp p.2).prod
  rcases hrel with hreal_eq | hstar
  · have hBA : B = A := by
      simp only [A, B]; congr 1; exact List.map_congr_left fun p hp ↦ by rw [(hreal_eq p hp).1]
    have hAim : ∀ u v, (A u v).im = 0 := by
      have hind : ∀ l : List (Matrix (Finset Γ) (Finset Γ) ℂ),
          (∀ X ∈ l, ∀ u v, (X u v).im = 0) → ∀ u v, (l.prod u v).im = 0 := by
        intro l hl
        induction l with
        | nil => intro u v; by_cases huv : u = v <;> simp [huv]
        | cons X xs ih =>
          intro u v; simp only [List.prod_cons, Matrix.mul_apply, Complex.im_sum]
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          simp [Complex.mul_im, hl X (List.mem_cons_self ..) u w,
            ih (fun Y hY ↦ hl Y (List.mem_cons_of_mem X hY)) w v]
      exact hind _ fun X hX ↦ by
        rcases List.mem_map.mp hX with ⟨p, hp, rfl⟩
        exact hexp_real p.1 (hreal_eq p hp).2
    have htrim : (Matrix.trace A).im = 0 := by simp [Matrix.trace, hAim]
    rw [hBA]
    have hsq : Matrix.trace A * Matrix.trace A = (((Matrix.trace A).re ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ext_iff]; simp [htrim, sq]
    rw [hsq]
    exact ⟨Complex.ofReal_im _, sq_nonneg _⟩
  · have hBA : B = A.map star := by
      have hind : ∀ l : List (Matrix (Finset Γ) (Finset Γ) ℂ ×
          Matrix (Finset Γ) (Finset Γ) ℂ),
          (∀ p ∈ l, p.2 = p.1.map star) →
          ((l.map fun p ↦ NormedSpace.exp p.2).prod :
            Matrix (Finset Γ) (Finset Γ) ℂ) =
            (l.map fun (p : Matrix (Finset Γ) (Finset Γ) ℂ ×
              Matrix (Finset Γ) (Finset Γ) ℂ) ↦ NormedSpace.exp p.1).prod.map star := by
        intro l hl
        induction l with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.prod_cons, hl p (List.mem_cons_self ..),
            ← exp_map_star_aux, ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq)]
          rw [← map_star_mul_aux]
      exact hind pairs hstar
    have htrB : Matrix.trace B = star (Matrix.trace A) := by rw [hBA]; simp [Matrix.trace]
    rw [htrB, Complex.star_def, Complex.mul_conj]
    exact ⟨by simp, Complex.normSq_nonneg _⟩

theorem h0_real_spinSplit {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ dt : ℝ) :
    ∃ H : Matrix (Finset Γ) (Finset Γ) ℂ,
      (∀ u v, (H u v).im = 0) ∧
      -(dt : ℂ) • hubbardH0 ε μ 0 0 = spinUpFock H + spinDownFock H := by
  let H : Matrix (Finset Γ) (Finset Γ) ℂ :=
    (-(dt / 2 : ℝ) : ℂ) • ∑ i : Γ, ∑ j : Γ,
      ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) • singleRealAB i j
  have him : ∀ u v, (H u v).im = 0 := fun u v ↦ by
    simp only [H, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Complex.im_sum,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    simp [singleRealAB_im_zero]
  refine ⟨H, him, ?_⟩
  have h0eq : -(dt : ℂ) • hubbardH0 (Γ := Γ) ε μ 0 0 =
      (-(dt / 2 : ℝ) : ℂ) • ∑ i : Γ, ∑ j : Γ,
        ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
          (Complex.I • (majoranaA (.up, i) * majoranaB (.up, j)) +
           Complex.I • (majoranaA (.down, i) * majoranaB (.down, j))) := by
    rw [show hubbardH0 (Γ := Γ) ε μ 0 0 = (Complex.I / 2) • ∑ i : Γ, ∑ j : Γ,
        ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
          (majoranaA (.up, i) * majoranaB (.up, j) +
            majoranaA (.down, i) * majoranaB (.down, j)) from by simp [hubbardH0_eq]]
    ext a b
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, smul_eq_mul, Finset.mul_sum,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [h0eq]
  have hrhs : spinUpFock H + spinDownFock H =
      (-(dt / 2 : ℝ) : ℂ) • ∑ i : Γ, ∑ j : Γ,
        ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
          (Complex.I • (majoranaA (.up, i) * majoranaB (.up, j)) +
           Complex.I • (majoranaA (.down, i) * majoranaB (.down, j))) := by
    simp only [H, spinUpFock_smul, spinDownFock_smul, ← sum_spinUpFock, ← sum_spinDownFock,
      ← I_mul_majoranaAB_up, ← I_mul_majoranaAB_down, smul_add, Finset.sum_add_distrib]
  exact hrhs.symm

theorem hsSiteOp1_spinSplit {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (c : ℂ) (ε₁ : ℝ) (φ : Γ → ℝ) :
    let Rup := -Complex.I * c
    let Rdn := Complex.I * (ε₁ : ℂ) * c
    (∑ j : Γ, (c * (φ j : ℂ)) • hsSiteOp1 ε₁ j) =
      spinUpFock (∑ j : Γ, (Rup * (φ j : ℂ)) • singleRealAB j j) +
      spinDownFock (∑ j : Γ, (Rdn * (φ j : ℂ)) • singleRealAB j j) := by
  intro Rup Rdn
  have hterm (j : Γ) : (c * (φ j : ℂ)) • hsSiteOp1 ε₁ j =
      spinUpFock ((Rup * (φ j : ℂ)) • singleRealAB j j) +
      spinDownFock ((Rdn * (φ j : ℂ)) • singleRealAB j j) := by
    rw [hsSiteOp1_eq, smul_sub, majoranaAB_up_eq, majoranaAB_down_eq, sub_eq_add_neg,
      smul_smul, ← neg_smul, ← spinUpFock_smul, ← spinDownFock_smul]
    simp_rw [smul_smul]
    exact congrArg₂ (· + ·)
      (congrArg spinUpFock (congrArg (· • singleRealAB j j) (by dsimp only [Rup]; ring)))
      (congrArg spinDownFock (congrArg (· • singleRealAB j j) (by dsimp only [Rdn]; ring)))
  simp_rw [hterm, Finset.sum_add_distrib, sum_spinUpFock, sum_spinDownFock]

end HadamardAndShiba

end Papers.arxiv_2511_13581
