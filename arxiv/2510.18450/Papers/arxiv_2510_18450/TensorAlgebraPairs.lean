module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sombuddha Bhattacharyya, Tuhin Mondal,
   Suman Kumar Sahoo, "The Momentum Light Ray Transform", arXiv:2510.18450v1,
   https://arxiv.org/abs/2510.18450v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18450.TensorAlgebraBase

/-!
# Ordered-Pair Decomposition of Symmetric Tensor Products

This module establishes the bijection between `Equiv.Perm (Fin (m' + 2))` and pairs of distinct
indices `(a, b)` together with `Equiv.Perm (Fin m')`, yielding the ordered-pair expansion
`symProd_apply_eq_sum_pairs` and fiber-preservation helpers for symmetric tensor components.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

section PairDecomposition

/-- Append two elements `a` and `b` to the end of `f : Fin m → α`. -/
abbrev snoc2 {α : Type*} {m : ℕ} (f : Fin m → α) (a b : α) : Fin (m + 2) → α :=
  Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) f a) b

theorem snoc2_def {α : Type*} {m : ℕ} (f : Fin m → α) (a b : α) :
    snoc2 f a b = Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) f a) b := rfl

theorem snoc2_castAdd {α : Type*} {m : ℕ} (f : Fin m → α) (a b : α) (j : Fin m) :
    snoc2 f a b (Fin.castAdd 2 j) = f j := by
  have h1 : Fin.castAdd 2 j = Fin.castSucc (Fin.castSucc j) := Fin.ext rfl
  rw [snoc2, h1, Fin.snoc_castSucc, Fin.snoc_castSucc]

@[simp]
theorem snoc2_natAdd_zero {α : Type*} {m : ℕ} (f : Fin m → α) (a b : α) :
    snoc2 f a b (Fin.natAdd m 0) = a := by
  have h1 : Fin.natAdd m (0 : Fin 2) = Fin.castSucc (Fin.last m) := Fin.ext rfl
  rw [snoc2, h1, Fin.snoc_castSucc, Fin.snoc_last]

@[simp]
theorem snoc2_natAdd_one {α : Type*} {m : ℕ} (f : Fin m → α) (a b : α) :
    snoc2 f a b (Fin.natAdd m 1) = b := by
  have h1 : Fin.natAdd m (1 : Fin 2) = Fin.last (m + 1) := Fin.ext rfl
  rw [snoc2, h1, Fin.snoc_last]

/-- Permutation on `Fin (m' + 2)` sending `Fin.natAdd m' 0 ↦ a` (when `a ≠ b`) and
`Fin.natAdd m' 1 ↦ b`. -/
def pairSwap {m' : ℕ} (a b : Fin (m' + 2)) : Equiv.Perm (Fin (m' + 2)) :=
  Equiv.swap (Fin.natAdd m' 0) a *
    Equiv.swap (Fin.natAdd m' 1) ((Equiv.swap (Fin.natAdd m' 0) a)⁻¹ b)

theorem pairSwap_natAdd_one {m' : ℕ} (a b : Fin (m' + 2)) :
    pairSwap a b (Fin.natAdd m' 1) = b := by
  dsimp only [pairSwap]
  simp

theorem pairSwap_natAdd_zero {m' : ℕ} {a b : Fin (m' + 2)} (hab : a ≠ b) :
    pairSwap a b (Fin.natAdd m' 0) = a := by
  dsimp only [pairSwap]
  have h01 : Fin.natAdd m' (0 : Fin 2) ≠ Fin.natAdd m' 1 := by simp [Fin.ext_iff]
  have hw0 : (Equiv.swap (Fin.natAdd m' 0) a) b ≠ Fin.natAdd m' 0 := by
    intro h
    apply hab
    have := congrArg (Equiv.swap (Fin.natAdd m' 0) a) h
    simpa using this.symm
  have hinv : (Equiv.swap (Fin.natAdd m' 0) a)⁻¹ b = (Equiv.swap (Fin.natAdd m' 0) a) b := by
    simp
  rw [Equiv.Perm.mul_apply, hinv, Equiv.swap_apply_of_ne_of_ne h01 hw0.symm,
    Equiv.swap_apply_left]

/-- Embed a permutation of `Fin m'` into `Equiv.Perm (Fin (m' + 2))` fixing the last two slots. -/
def liftPerm {m' : ℕ} (τ : Equiv.Perm (Fin m')) : Equiv.Perm (Fin (m' + 2)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr τ (Equiv.refl (Fin 2))).trans finSumFinEquiv)

@[simp]
theorem liftPerm_castAdd {m' : ℕ} (τ : Equiv.Perm (Fin m')) (j : Fin m') :
    liftPerm τ (Fin.castAdd 2 j) = Fin.castAdd 2 (τ j) := by
  simp [liftPerm]

@[simp]
theorem liftPerm_natAdd {m' : ℕ} (τ : Equiv.Perm (Fin m')) (k : Fin 2) :
    liftPerm τ (Fin.natAdd m' k) = Fin.natAdd m' k := by
  simp [liftPerm]

/-- Bijection between `Equiv.Perm (Fin (m' + 2))` and distinct ordered pairs `(a, b)` together
with a permutation of the remaining `m'` indices. -/
def permPairEquiv (m' : ℕ) :
    ({ p : Fin (m' + 2) × Fin (m' + 2) // p.1 ≠ p.2 } × Equiv.Perm (Fin m')) ≃
      Equiv.Perm (Fin (m' + 2)) := by
  refine Equiv.ofBijective
    (fun q ↦ pairSwap q.1.1.1 q.1.1.2 * liftPerm q.2) ⟨?_, ?_⟩
  · rintro ⟨⟨⟨a₁, b₁⟩, h₁⟩, τ₁⟩ ⟨⟨⟨a₂, b₂⟩, h₂⟩, τ₂⟩ h
    have ha : a₁ = a₂ := by
      have h0 := congrArg (fun π ↦ π (Fin.natAdd m' 0)) h
      simpa [Equiv.Perm.mul_apply, pairSwap_natAdd_zero h₁, pairSwap_natAdd_zero h₂] using h0
    have hb : b₁ = b₂ := by
      have h1 := congrArg (fun π ↦ π (Fin.natAdd m' 1)) h
      simpa [Equiv.Perm.mul_apply, pairSwap_natAdd_one] using h1
    subst ha hb
    have hperm : liftPerm τ₁ = liftPerm τ₂ := mul_left_cancel h
    have hτ : τ₁ = τ₂ := by
      ext j
      have hj := congrArg (fun π ↦ π (Fin.castAdd 2 j)) hperm
      simpa [Fin.ext_iff] using hj
    subst hτ
    rfl
  · intro π
    let m₀ : Fin (m' + 2) := Fin.natAdd m' 0
    let m₁ : Fin (m' + 2) := Fin.natAdd m' 1
    let a := π m₀
    let b := π m₁
    have hab : a ≠ b := by
      intro heq
      have h01 : m₀ = m₁ := π.injective heq
      have : (m' : ℕ) = m' + 1 := congrArg Fin.val h01
      omega
    let σ : Equiv.Perm (Fin (m' + 2)) := (pairSwap a b)⁻¹ * π
    have hσ0 : σ m₀ = m₀ :=
      (pairSwap a b).symm_apply_eq.mpr (pairSwap_natAdd_zero hab).symm
    have hσ1 : σ m₁ = m₁ :=
      (pairSwap a b).symm_apply_eq.mpr (pairSwap_natAdd_one a b).symm
    have hlt : ∀ (s : Equiv.Perm (Fin (m' + 2))) (hs0 : s m₀ = m₀) (hs1 : s m₁ = m₁)
        (j : Fin m'), (s (Fin.castAdd 2 j)).1 < m' := by
      intro s hs0 hs1 j
      have hj0 : Fin.castAdd 2 j ≠ m₀ :=
        fun h ↦ by have := congrArg Fin.val h; simp [m₀] at this; omega
      have hj1 : Fin.castAdd 2 j ≠ m₁ :=
        fun h ↦ by have := congrArg Fin.val h; simp [m₁] at this; omega
      have hne0 : s (Fin.castAdd 2 j) ≠ m₀ := fun h ↦ hj0 (s.injective (h.trans hs0.symm))
      have hne1 : s (Fin.castAdd 2 j) ≠ m₁ := fun h ↦ hj1 (s.injective (h.trans hs1.symm))
      have hv0 : (s (Fin.castAdd 2 j)).1 ≠ m' := fun h ↦ hne0 (Fin.ext (by simpa [m₀] using h))
      have hv1 : (s (Fin.castAdd 2 j)).1 ≠ m' + 1 :=
        fun h ↦ hne1 (Fin.ext (by simpa [m₁] using h))
      omega
    have hσinv0 : σ⁻¹ m₀ = m₀ := (Equiv.symm_apply_eq σ).mpr hσ0.symm
    have hσinv1 : σ⁻¹ m₁ = m₁ := (Equiv.symm_apply_eq σ).mpr hσ1.symm
    let τ : Equiv.Perm (Fin m') :=
      { toFun := fun j ↦ ⟨(σ (Fin.castAdd 2 j)).1, hlt σ hσ0 hσ1 j⟩
        invFun := fun j ↦ ⟨(σ⁻¹ (Fin.castAdd 2 j)).1, hlt σ⁻¹ hσinv0 hσinv1 j⟩
        left_inv := fun j ↦ Fin.ext (by
          have h1 : Fin.castAdd 2 ⟨(σ (Fin.castAdd 2 j)).1, hlt σ hσ0 hσ1 j⟩ =
              σ (Fin.castAdd 2 j) := Fin.ext rfl
          change (σ⁻¹ (Fin.castAdd 2 ⟨(σ (Fin.castAdd 2 j)).1, hlt σ hσ0 hσ1 j⟩)).1 = j.1
          rw [h1]
          simp)
        right_inv := fun j ↦ Fin.ext (by
          have h1 : Fin.castAdd 2 ⟨(σ⁻¹ (Fin.castAdd 2 j)).1, hlt σ⁻¹ hσinv0 hσinv1 j⟩ =
              σ⁻¹ (Fin.castAdd 2 j) := Fin.ext rfl
          change (σ (Fin.castAdd 2 ⟨(σ⁻¹ (Fin.castAdd 2 j)).1, hlt σ⁻¹ hσinv0 hσinv1 j⟩)).1 = j.1
          rw [h1]
          simp) }
    refine ⟨⟨⟨(a, b), hab⟩, τ⟩, ?_⟩
    have hl : liftPerm τ = σ := by
      ext i
      by_cases hi : i.1 < m'
      · have hi' : i = Fin.castAdd 2 ⟨i.1, hi⟩ := Fin.ext rfl
        rw [hi', liftPerm_castAdd]
        rfl
      · have hcases : i = m₀ ∨ i = m₁ := by
          by_cases h0 : i.1 = m'
          · exact Or.inl (Fin.ext (by simpa [m₀] using h0))
          · exact Or.inr (Fin.ext (by simp [m₁]; omega))
        rcases hcases with rfl | rfl
        · rw [show m₀ = Fin.natAdd m' 0 from rfl, liftPerm_natAdd]
          exact congrArg Fin.val hσ0.symm
        · rw [show m₁ = Fin.natAdd m' 1 from rfl, liftPerm_natAdd]
          exact congrArg Fin.val hσ1.symm
    simp [σ, hl]

@[simp]
theorem permPairEquiv_apply (m' : ℕ)
    (q : { p : Fin (m' + 2) × Fin (m' + 2) // p.1 ≠ p.2 } × Equiv.Perm (Fin m')) :
    permPairEquiv m' q = pairSwap q.1.1.1 q.1.1.2 * liftPerm q.2 := by
  dsimp only [permPairEquiv]
  rfl

/-- Ordered-pair formula for `symProd v u` when `u ∈ SymmetricTensorSpace E m'`. -/
theorem symProd_apply_eq_sum_pairs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m' : ℕ} (v : E [×2]→L[ℝ] ℂ) {u : E [×m']→L[ℝ] ℂ}
    (hu : u ∈ SymmetricTensorSpace E m') (x : Fin (m' + 2) → E) :
    symProd v u x = (((m' + 2 : ℂ) * (m' + 1 : ℂ))⁻¹) *
      ∑ a : Fin (m' + 2), ∑ b : Fin (m' + 2),
        if a = b then 0 else
          u (fun j ↦ x (pairSwap a b (Fin.castAdd 2 j))) * v ![x a, x b] := by
  rw [symProd_apply]
  let G : Equiv.Perm (Fin (m' + 2)) → ℂ := fun π ↦
    u (fun j ↦ x (π (Fin.castAdd 2 j))) * v (fun j ↦ x (π (Fin.natAdd m' j)))
  have hsum :
      ∑ π : Equiv.Perm (Fin (m' + 2)), G π =
        (Nat.factorial m' : ℂ) *
          ∑ p : { p : Fin (m' + 2) × Fin (m' + 2) // p.1 ≠ p.2 },
            u (fun j ↦ x (pairSwap p.1.1 p.1.2 (Fin.castAdd 2 j))) * v ![x p.1.1, x p.1.2] := by
    have hbij : ∑ π : Equiv.Perm (Fin (m' + 2)), G π =
        ∑ q : { p : Fin (m' + 2) × Fin (m' + 2) // p.1 ≠ p.2 } × Equiv.Perm (Fin m'),
          G (permPairEquiv m' q) :=
      (Fintype.sum_equiv (permPairEquiv m') (fun q ↦ G (permPairEquiv m' q)) G
        (fun _ ↦ rfl)).symm
    rw [hbij, Fintype.sum_prod_type]
    have hconst : ∀ p : { p : Fin (m' + 2) × Fin (m' + 2) // p.1 ≠ p.2 },
        ∑ τ : Equiv.Perm (Fin m'), G (permPairEquiv m' (p, τ)) =
          (Nat.factorial m' : ℂ) *
            (u (fun j ↦ x (pairSwap p.1.1 p.1.2 (Fin.castAdd 2 j))) * v ![x p.1.1, x p.1.2]) := by
      rintro ⟨⟨a, b⟩, hab⟩
      have hterm : ∀ τ : Equiv.Perm (Fin m'),
          G (permPairEquiv m' (⟨(a, b), hab⟩, τ)) =
            u (fun j ↦ x (pairSwap a b (Fin.castAdd 2 j))) * v ![x a, x b] := by
        intro τ
        simp only [G, permPairEquiv_apply]
        have hu' : (fun j ↦ x ((pairSwap a b * liftPerm τ) (Fin.castAdd 2 j))) =
            (fun j ↦ x (pairSwap a b (Fin.castAdd 2 j))) ∘ τ := by
          ext j; simp [Equiv.Perm.mul_apply]
        have hv' : (fun j ↦ x ((pairSwap a b * liftPerm τ) (Fin.natAdd m' j))) = ![x a, x b] := by
          ext j
          fin_cases j
          · simp [Equiv.Perm.mul_apply, pairSwap_natAdd_zero hab]
          · simp [Equiv.Perm.mul_apply, pairSwap_natAdd_one]
        rw [hu', hv', (mem_symmetricTensorSpace_iff.mp hu) τ _]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
    simp_rw [hconst, ← Finset.mul_sum]
  change ((Nat.factorial (m' + 2) : ℂ)⁻¹) * ∑ π : Equiv.Perm (Fin (m' + 2)), G π = _
  rw [hsum]
  have hfac_eq :
      ((Nat.factorial (m' + 2) : ℂ)⁻¹) * (Nat.factorial m' : ℂ) =
        (((m' + 2 : ℂ) * (m' + 1 : ℂ))⁻¹) := by
    have hnat : Nat.factorial (m' + 2) = (m' + 2) * (m' + 1) * Nat.factorial m' := by
      rw [Nat.factorial_succ (m' + 1), Nat.factorial_succ m']
      ring
    have hm' : (Nat.factorial m' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m')
    have hm1 : (m' + 1 : ℂ) ≠ 0 := by norm_cast
    have hm2 : (m' + 2 : ℂ) ≠ 0 := by norm_cast
    rw [hnat]
    push_cast
    field_simp [hm', hm1, hm2]
  rw [← mul_assoc, hfac_eq]
  congr 1
  calc
    ∑ p : { p : Fin (m' + 2) × Fin (m' + 2) // p.1 ≠ p.2 },
        u (fun j ↦ x (pairSwap p.1.1 p.1.2 (Fin.castAdd 2 j))) * v ![x p.1.1, x p.1.2]
      = ∑ p ∈ Finset.univ.filter (fun p : Fin (m' + 2) × Fin (m' + 2) ↦ p.1 ≠ p.2),
          u (fun j ↦ x (pairSwap p.1 p.2 (Fin.castAdd 2 j))) * v ![x p.1, x p.2] := by
        symm
        exact Finset.sum_subtype (Finset.univ.filter _) (fun _ ↦ by simp) _
    _ = ∑ p : Fin (m' + 2) × Fin (m' + 2),
          if p.1 = p.2 then 0 else
            u (fun j ↦ x (pairSwap p.1 p.2 (Fin.castAdd 2 j))) * v ![x p.1, x p.2] := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases h : p.1 = p.2 <;> simp [h]
    _ = ∑ a : Fin (m' + 2), ∑ b : Fin (m' + 2),
          if a = b then 0 else
            u (fun j ↦ x (pairSwap a b (Fin.castAdd 2 j))) * v ![x a, x b] :=
        Fintype.sum_prod_type _

theorem pairSwap_castAdd_injective {m' : ℕ} (a b : Fin (m' + 2)) :
    Function.Injective (fun j : Fin m' ↦ pairSwap a b (Fin.castAdd 2 j)) :=
  fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val ((pairSwap a b).injective h))

theorem mem_range_pairSwap_castAdd {m' : ℕ} {a b : Fin (m' + 2)} (hab : a ≠ b)
    (i : Fin (m' + 2)) :
    (∃ j : Fin m', pairSwap a b (Fin.castAdd 2 j) = i) ↔ i ≠ a ∧ i ≠ b := by
  let k := (pairSwap a b)⁻¹ i
  have hk : pairSwap a b k = i := Equiv.apply_symm_apply (pairSwap a b) i
  have hia : i ≠ a ↔ k ≠ Fin.natAdd m' 0 := by
    constructor
    · intro h heq; apply h; rw [← hk, heq, pairSwap_natAdd_zero hab]
    · intro h heq; apply h; apply (pairSwap a b).injective; rw [hk, heq, pairSwap_natAdd_zero hab]
  have hib : i ≠ b ↔ k ≠ Fin.natAdd m' 1 := by
    constructor
    · intro h heq; apply h; rw [← hk, heq, pairSwap_natAdd_one]
    · intro h heq; apply h; apply (pairSwap a b).injective; rw [hk, heq, pairSwap_natAdd_one]
  rw [hia, hib]
  constructor
  · rintro ⟨j, hj⟩
    have hkj : Fin.castAdd 2 j = k := (pairSwap a b).injective (hj.trans hk.symm)
    rw [← hkj]
    exact ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
      fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩
  · rintro ⟨hk0, hk1⟩
    have hlt : k.1 < m' := by
      have hv0 : k.1 ≠ m' := fun h ↦ hk0 (Fin.ext (by simpa using h))
      have hv1 : k.1 ≠ m' + 1 := fun h ↦ hk1 (Fin.ext (by simpa using h))
      omega
    refine ⟨⟨k.1, hlt⟩, ?_⟩
    have hkj : Fin.castAdd 2 ⟨k.1, hlt⟩ = k := Fin.ext rfl
    rw [hkj, hk]

theorem tensorComp_comp_eq_of_bij_range {d m' : ℕ}
    {T : (EuclideanSpace ℝ (Fin d)) [×m']→L[ℝ] ℂ}
    (hT : T ∈ SymmetricTensorSpace (EuclideanSpace ℝ (Fin d)) m')
    (idx : Fin (m' + 2) → Fin d)
    {e₁ e₂ : Fin m' → Fin (m' + 2)}
    (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    (hrange : ∀ i : Fin (m' + 2), (∃ j, e₁ j = i) ↔ (∃ j, e₂ j = i)) :
    tensorComp T (idx ∘ e₁) = tensorComp T (idx ∘ e₂) := by
  refine tensorComp_eq_of_fiber_card hT fun y ↦ ?_
  have himg : ∀ (e : Fin m' → Fin (m' + 2)), Function.Injective e →
      (Finset.univ.filter fun j : Fin m' ↦ idx (e j) = y).card =
        (Finset.univ.filter fun i : Fin (m' + 2) ↦ (∃ j, e j = i) ∧ idx i = y).card := by
    intro e he
    rw [← Finset.card_image_of_injective _ he]
    congr 1
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, rfl⟩, hj⟩
    · rintro ⟨⟨j, rfl⟩, hj⟩; exact ⟨j, hj, rfl⟩
  simp only [Function.comp_apply]
  rw [himg e₁ he₁, himg e₂ he₂]
  congr 1
  refine Finset.filter_congr fun i _ ↦ ?_
  rw [hrange i]

theorem choose_two_add_two_inv (m' : ℕ) :
    ((Nat.choose (m' + 2) 2 : ℂ)⁻¹) = 2 * (((m' + 2 : ℂ) * (m' + 1 : ℂ))⁻¹) := by
  have h2 : Nat.choose (m' + 2) 2 * 2 = (m' + 2) * (m' + 1) := by
    rw [Nat.choose_two_right]
    have hsub : m' + 2 - 1 = m' + 1 := by omega
    rw [hsub]
    have heven : 2 ∣ (m' + 2) * (m' + 1) := by
      rcases Nat.even_or_odd m' with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · refine ⟨(k + 1) * (2 * k + 1), by ring⟩
      · refine ⟨(2 * k + 3) * (k + 1), by ring⟩
    exact Nat.div_mul_cancel heven
  have h2C : (Nat.choose (m' + 2) 2 : ℂ) * 2 = (m' + 2 : ℂ) * (m' + 1 : ℂ) := by
    exact_mod_cast h2
  have hm1 : (m' + 1 : ℂ) ≠ 0 := by norm_cast
  have hm2 : (m' + 2 : ℂ) ≠ 0 := by norm_cast
  have hm' : (m' + 2 : ℂ) * (m' + 1 : ℂ) ≠ 0 := mul_ne_zero hm2 hm1
  have hc : (Nat.choose (m' + 2) 2 : ℂ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h2C
    exact hm' h2C.symm
  field_simp [hc, hm']
  exact h2C.symm

end PairDecomposition

end Papers.arxiv_2510_18450
