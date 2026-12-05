module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Harman, "The permutation dimension of
   the Klein 4-group", arXiv:2507.11469, https://arxiv.org/abs/2507.11469, DOI:
   https://doi.org/10.1007/s10468-026-10424-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11469.Indecomposables
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The `W`-Shaped Odd-Dimensional Indecomposable Modules `W_{2n+1}`

This module formalizes the `W`-shaped odd-dimensional indecomposable `k[V₄]`-modules
`W_{2n+1}` (`n ≥ 1`) from Section 2.B of Henry Harman, *"The permutation
dimension of the Klein 4-group"* (`arXiv:2507.11469`), including their standard `k`-basis,
`a`/`b`-actions, socle dimension `n`, and indecomposability via local endomorphism rings.

## Main declarations

- `Papers.arxiv_2507_11469.WMod`, `Papers.arxiv_2507_11469.wU`,
  `Papers.arxiv_2507_11469.wV`, `Papers.arxiv_2507_11469.wBasis`,
  `Papers.arxiv_2507_11469.wMod_finrank`.
- `Papers.arxiv_2507_11469.wMod_socle_finrank`,
  `Papers.arxiv_2507_11469.wMod_indecomposable`.

## Source correspondence

- `Klein_ppdim.tex`, Section 2.B: `W_{2n+1}` construction, diagram,
  actions, and indecomposability.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_11469

open scoped MonoidAlgebra

section WFamily

variable (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

/-- Linear operator representing `a = σ + 1` on the carrier of `W_{2n+1}`. -/
def wAOp (n : ℕ) :
    ((Fin (n + 1) → k) × (Fin n → k)) →ₗ[k] ((Fin (n + 1) → k) × (Fin n → k)) where
  toFun p := (0, fun j ↦ p.1 j.succ)
  map_add' _ _ := by ext j <;> simp
  map_smul' _ _ := by ext j <;> simp

omit [CharP k 2] in
@[simp]
lemma wAOp_apply (n : ℕ) (p : (Fin (n + 1) → k) × (Fin n → k)) :
    wAOp k n p = (0, fun j ↦ p.1 j.succ) := rfl

/-- Linear operator representing `b = τ + 1` on the carrier of `W_{2n+1}`. -/
def wBOp (n : ℕ) :
    ((Fin (n + 1) → k) × (Fin n → k)) →ₗ[k] ((Fin (n + 1) → k) × (Fin n → k)) where
  toFun p := (0, fun j ↦ p.1 j.castSucc)
  map_add' _ _ := by ext j <;> simp
  map_smul' _ _ := by ext j <;> simp

omit [CharP k 2] in
@[simp]
lemma wBOp_apply (n : ℕ) (p : (Fin (n + 1) → k) × (Fin n → k)) :
    wBOp k n p = (0, fun j ↦ p.1 j.castSucc) := rfl

omit [CharP k 2] in
lemma wAOp_comp_wAOp (n : ℕ) : wAOp k n ∘ₗ wAOp k n = 0 := by
  apply LinearMap.ext; intro p
  ext r <;> simp [wAOp_apply]

omit [CharP k 2] in
lemma wBOp_comp_wBOp (n : ℕ) : wBOp k n ∘ₗ wBOp k n = 0 := by
  apply LinearMap.ext; intro p
  ext r <;> simp [wBOp_apply]

omit [CharP k 2] in
lemma wAOp_comm_wBOp (n : ℕ) : wAOp k n ∘ₗ wBOp k n = wBOp k n ∘ₗ wAOp k n := by
  apply LinearMap.ext; intro p
  ext r <;> simp [wAOp_apply, wBOp_apply]

/-- The `k[G]`-representation for `W_{2n+1}` (`n ≥ 1`). -/
noncomputable def wModRep (n : ℕ) :
    Representation k G ((Fin (n + 1) → k) × (Fin n → k)) :=
  mkKleinRep k hσ hτ hστ (wAOp k n) (wBOp k n)
    (wAOp_comp_wAOp k n) (wBOp_comp_wBOp k n) (wAOp_comm_wBOp k n)

/-- The `k[G]`-module `W_{2n+1}` of dimension `2n + 1`. -/
abbrev WMod (n : ℕ) := (wModRep k hσ hτ hστ n).asModule

/-- Upper basis element `u_i` (`i : Fin (n + 1)`) of `W_{2n+1}`. -/
noncomputable def wU {n : ℕ} (i : Fin (n + 1)) : WMod k hσ hτ hστ n :=
  (wModRep k hσ hτ hστ n).asModuleEquiv.symm (Pi.single i 1, 0)

/-- Lower basis element `v_j` (`j : Fin n`) of `W_{2n+1}`. -/
noncomputable def wV {n : ℕ} (j : Fin n) : WMod k hσ hτ hστ n :=
  (wModRep k hσ hτ hστ n).asModuleEquiv.symm (0, Pi.single j 1)

private lemma wModRep_aGen_smul (n : ℕ) (p : (Fin (n + 1) → k) × (Fin n → k)) :
    aGen k σ • ((wModRep k hσ hτ hστ n).asModuleEquiv.symm p) =
      (wModRep k hσ hτ hστ n).asModuleEquiv.symm (wAOp k n p) :=
  mkKleinRep_aGen_smul k hσ hτ hστ (wAOp k n) (wBOp k n)
    (wAOp_comp_wAOp k n) (wBOp_comp_wBOp k n) (wAOp_comm_wBOp k n) p

private lemma wModRep_bGen_smul (n : ℕ) (p : (Fin (n + 1) → k) × (Fin n → k)) :
    bGen k τ • ((wModRep k hσ hτ hστ n).asModuleEquiv.symm p) =
      (wModRep k hσ hτ hστ n).asModuleEquiv.symm (wBOp k n p) :=
  mkKleinRep_bGen_smul k hσ hτ hστ (wAOp k n) (wBOp k n)
    (wAOp_comp_wAOp k n) (wBOp_comp_wBOp k n) (wAOp_comm_wBOp k n) p

lemma wMod_finrank (n : ℕ) : Module.finrank k (WMod k hσ hτ hστ n) = 2 * n + 1 := by
  rw [(wModRep k hσ hτ hστ n).asModuleEquiv.finrank_eq, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- Standard `k`-basis `{u_0,...,u_n} ∪ {v_1,...,v_n}` of `W_{2n+1}`. -/
noncomputable def wBasis (n : ℕ) :
    Module.Basis (Fin (n + 1) ⊕ Fin n) k (WMod k hσ hτ hστ n) :=
  ((Pi.basisFun k (Fin (n + 1))).prod (Pi.basisFun k (Fin n))).map
    (wModRep k hσ hτ hστ n).asModuleEquiv.symm

@[simp]
lemma wBasis_inl (n : ℕ) (i : Fin (n + 1)) :
    wBasis k hσ hτ hστ n (Sum.inl i) = wU k hσ hτ hστ i := by
  dsimp [wBasis, wU]
  congr 1
  ext r
  · simp [Pi.single_apply]
  · simp

@[simp]
lemma wBasis_inr (n : ℕ) (j : Fin n) :
    wBasis k hσ hτ hστ n (Sum.inr j) = wV k hσ hτ hστ j := by
  dsimp [wBasis, wV]
  congr 1
  ext r
  · simp
  · simp [Pi.single_apply]

@[simp]
lemma wMod_aGen_u_zero (n : ℕ) :
    aGen k σ • wU k hσ hτ hστ (0 : Fin (n + 1)) = 0 := by
  dsimp [wU]
  rw [wModRep_aGen_smul]
  rw [show wAOp k n (Pi.single 0 1, 0) = 0 from
    Prod.ext rfl (funext fun r ↦ by simp [wAOp_apply, Fin.succ_ne_zero])]
  exact map_zero _

@[simp]
lemma wMod_aGen_u_succ {n : ℕ} (j : Fin n) :
    aGen k σ • wU k hσ hτ hστ j.succ = wV k hσ hτ hστ j := by
  dsimp [wU, wV]
  rw [wModRep_aGen_smul]
  congr 1
  refine Prod.ext rfl (funext fun r ↦ ?_)
  rw [wAOp_apply]
  dsimp
  by_cases h : r = j
  · subst h; simp
  · rw [Pi.single_eq_of_ne (Fin.succ_inj.ne.mpr h), Pi.single_eq_of_ne h]

@[simp]
lemma wMod_bGen_u_castSucc {n : ℕ} (j : Fin n) :
    bGen k τ • wU k hσ hτ hστ j.castSucc = wV k hσ hτ hστ j := by
  dsimp [wU, wV]
  rw [wModRep_bGen_smul]
  congr 1
  refine Prod.ext rfl (funext fun r ↦ ?_)
  rw [wBOp_apply]
  dsimp
  by_cases h : r = j
  · subst h; simp
  · rw [Pi.single_eq_of_ne (Fin.castSucc_inj.ne.mpr h), Pi.single_eq_of_ne h]

@[simp]
lemma wMod_bGen_u_last (n : ℕ) :
    bGen k τ • wU k hσ hτ hστ (Fin.last n) = 0 := by
  dsimp [wU]
  rw [wModRep_bGen_smul]
  rw [show wBOp k n (Pi.single (Fin.last n) 1, 0) = 0 from
    Prod.ext rfl (funext fun r ↦ by simp [wBOp_apply, Fin.castSucc_ne_last])]
  exact map_zero _

@[simp]
lemma wMod_aGen_v {n : ℕ} (j : Fin n) : aGen k σ • wV k hσ hτ hστ j = 0 := by
  dsimp [wV]
  rw [wModRep_aGen_smul]
  rw [show wAOp k n (0, Pi.single j 1) = 0 from Prod.ext rfl rfl]
  exact map_zero _

@[simp]
lemma wMod_bGen_v {n : ℕ} (j : Fin n) : bGen k τ • wV k hσ hτ hστ j = 0 := by
  dsimp [wV]
  rw [wModRep_bGen_smul]
  rw [show wBOp k n (0, Pi.single j 1) = 0 from Prod.ext rfl rfl]
  exact map_zero _

lemma wMod_ab_eq_zero (n : ℕ) (x : WMod k hσ hτ hστ n) :
    (aGen k σ * bGen k τ) • x = 0 := by
  let ρ := wModRep k hσ hτ hστ n
  rw [mul_smul, ← ρ.asModuleEquiv.symm_apply_apply x]
  rw [wModRep_bGen_smul, wModRep_aGen_smul]
  have h0 : wAOp k n (wBOp k n (ρ.asModuleEquiv x)) = 0 := Prod.ext rfl rfl
  rw [h0, map_zero]

lemma wMod_ker_a_inf_ker_b {n : ℕ} (hn : 1 ≤ n) :
    ∀ x : WMod k hσ hτ hστ n,
      (aGen k σ • x = 0 ∧ bGen k τ • x = 0) ↔
        ((wModRep k hσ hτ hστ n).asModuleEquiv x).1 = 0 := by
  intro x
  let ρ := wModRep k hσ hτ hστ n
  have hx : x = ρ.asModuleEquiv.symm (ρ.asModuleEquiv x) :=
    (ρ.asModuleEquiv.symm_apply_apply x).symm
  conv_lhs => rw [hx, wModRep_aGen_smul, wModRep_bGen_smul]
  simp only [LinearEquiv.map_eq_zero_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, wAOp_apply,
    wBOp_apply, true_and]
  constructor
  · rintro ⟨ha, hb⟩
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have h0 : (0 : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).castSucc := rfl
      rw [h0]
      exact congrFun hb ⟨0, hn⟩
    · exact congrFun ha j
  · intro h1
    rw [h1]
    exact ⟨rfl, rfl⟩

lemma wMod_socle_finrank {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank k (kleinSocle k σ τ (WMod k hσ hτ hστ n)) = n := by
  let e : kleinSocle k σ τ (WMod k hσ hτ hστ n) ≃ₗ[k] (Fin n → k) :=
    { toFun := fun x ↦ ((wModRep k hσ hτ hστ n).asModuleEquiv x.1).2
      invFun := fun v ↦ ⟨(wModRep k hσ hτ hστ n).asModuleEquiv.symm (0, v),
        (wMod_ker_a_inf_ker_b k hσ hτ hστ hn _).mpr (by rw [LinearEquiv.apply_symm_apply])⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have h1 := (wMod_ker_a_inf_ker_b k hσ hτ hστ hn x.1).mp x.2
        apply (wModRep k hσ hτ hστ n).asModuleEquiv.injective
        rw [LinearEquiv.apply_symm_apply]
        exact Prod.ext h1.symm rfl
      right_inv := fun v ↦ by dsimp; rw [LinearEquiv.apply_symm_apply]
      map_add' := fun x y ↦ by dsimp; rw [map_add, Prod.snd_add]
      map_smul' := fun c x ↦ by dsimp; rw [map_smul, Prod.smul_snd] }
  exact e.finrank_eq.trans (by simp)

/-- Every `k[G]`-endomorphism of `W_{2n+1}` (`n ≥ 1`) acts as a scalar on `W_{2n+1} / rad`. -/
private theorem wMod_end_structure (n : ℕ)
    (F : Module.End k[G] (WMod k hσ hτ hστ n)) :
    let F₀ := (wModRep k hσ hτ hστ n).asModuleEquiv.toLinearMap ∘ₗ
      F.restrictScalars k ∘ₗ (wModRep k hσ hτ hστ n).asModuleEquiv.symm.toLinearMap
    ∃ c : k, (∀ u, (F₀ (u, 0)).1 = c • u) ∧ (∀ v, F₀ (0, v) = (0, c • v)) := by
  intro F₀
  let ρ := wModRep k hσ hτ hστ n
  have hFA : ∀ p, F₀ (wAOp k n p) = wAOp k n (F₀ p) := fun p ↦ by
    dsimp only [F₀]
    change (wModRep k hσ hτ hστ n).asModuleEquiv
        (F ((wModRep k hσ hτ hστ n).asModuleEquiv.symm (wAOp k n p))) =
      wAOp k n (F₀ p)
    rw [← wModRep_aGen_smul k hσ hτ hστ n p, F.map_smul]
    have hs := wModRep_aGen_smul k hσ hτ hστ n
      ((wModRep k hσ hτ hστ n).asModuleEquiv
        (F ((wModRep k hσ hτ hστ n).asModuleEquiv.symm p)))
    rw [LinearEquiv.symm_apply_apply] at hs
    rw [hs, LinearEquiv.apply_symm_apply]
    rfl
  have hFB : ∀ p, F₀ (wBOp k n p) = wBOp k n (F₀ p) := fun p ↦ by
    dsimp only [F₀]
    change (wModRep k hσ hτ hστ n).asModuleEquiv
        (F ((wModRep k hσ hτ hστ n).asModuleEquiv.symm (wBOp k n p))) =
      wBOp k n (F₀ p)
    rw [← wModRep_bGen_smul k hσ hτ hστ n p, F.map_smul]
    have hs := wModRep_bGen_smul k hσ hτ hστ n
      ((wModRep k hσ hτ hστ n).asModuleEquiv
        (F ((wModRep k hσ hτ hστ n).asModuleEquiv.symm p)))
    rw [LinearEquiv.symm_apply_apply] at hs
    rw [hs, LinearEquiv.apply_symm_apply]
    rfl
  have hF0_fst : ∀ v : Fin n → k, (F₀ (0, v)).1 = 0 := fun v ↦ by
    have hv : (0, v) = wAOp k n (Fin.cons (α := fun _ ↦ k) 0 v, 0) :=
      Prod.ext rfl (funext fun r ↦ by simp [wAOp_apply])
    rw [hv, hFA, wAOp_apply]
  let φ : (Fin (n + 1) → k) →ₗ[k] (Fin (n + 1) → k) :=
    { toFun := fun u ↦ (F₀ (u, 0)).1
      map_add' := fun u₁ u₂ ↦ by
        rw [show (u₁ + u₂, (0 : Fin n → k)) = (u₁, 0) + (u₂, 0) by ext <;> simp,
          map_add, Prod.fst_add]
      map_smul' := fun r u ↦ by
        rw [show (r • u, (0 : Fin n → k)) = r • (u, 0) by ext <;> simp,
          map_smul]
        rfl }
  let ψ : (Fin n → k) →ₗ[k] (Fin n → k) :=
    { toFun := fun v ↦ (F₀ (0, v)).2
      map_add' := fun v₁ v₂ ↦ by
        rw [show ((0 : Fin (n + 1) → k), v₁ + v₂) = (0, v₁) + (0, v₂) by ext <;> simp,
          map_add, Prod.snd_add]
      map_smul' := fun r v ↦ by
        rw [show ((0 : Fin (n + 1) → k), r • v) = r • (0, v) by ext <;> simp,
          map_smul]
        rfl }
  have hψA : ∀ u r, ψ (fun j ↦ u j.succ) r = φ u r.succ := fun u r ↦ by
    have h := congrFun (congrArg Prod.snd (hFA (u, 0))) r
    rw [wAOp_apply, wAOp_apply] at h
    exact h
  have hψB : ∀ u r, ψ (fun j ↦ u j.castSucc) r = φ u r.castSucc := fun u r ↦ by
    have h := congrFun (congrArg Prod.snd (hFB (u, 0))) r
    rw [wBOp_apply, wBOp_apply] at h
    exact h
  let c : Fin (n + 1) → Fin (n + 1) → k := fun i j ↦ φ (Pi.single j 1) i
  have hc_step : ∀ r s : Fin n, c r.succ s.succ = c r.castSucc s.castSucc := by
    intro r s
    have hA : (fun j : Fin n ↦ (Pi.single s.succ (1 : k) : Fin (n + 1) → k) j.succ) =
        Pi.single s 1 := by
      ext j
      by_cases hj : j = s
      · subst hj; simp
      · rw [Pi.single_eq_of_ne (Fin.succ_inj.ne.mpr hj), Pi.single_eq_of_ne hj]
    have hB : (fun j : Fin n ↦ (Pi.single s.castSucc (1 : k) : Fin (n + 1) → k) j.castSucc) =
        Pi.single s 1 := by
      ext j
      by_cases hj : j = s
      · subst hj; simp
      · rw [Pi.single_eq_of_ne (Fin.castSucc_inj.ne.mpr hj), Pi.single_eq_of_ne hj]
    have eA := hψA (Pi.single s.succ 1) r
    have eB := hψB (Pi.single s.castSucc 1) r
    rw [hA] at eA
    rw [hB] at eB
    exact eA.symm.trans eB
  have hc_top : ∀ r : Fin n, c r.succ 0 = 0 := by
    intro r
    have hA : (fun j : Fin n ↦ (Pi.single (0 : Fin (n + 1)) (1 : k) : Fin (n + 1) → k) j.succ) =
        0 := by
      ext j; simp [Fin.succ_ne_zero]
    have eA := hψA (Pi.single (0 : Fin (n + 1)) 1) r
    rw [hA, map_zero] at eA
    exact eA.symm
  have hc_bot : ∀ r : Fin n, c r.castSucc (Fin.last n) = 0 := by
    intro r
    have hB : (fun j : Fin n ↦ (Pi.single (Fin.last n) (1 : k) : Fin (n + 1) → k) j.castSucc) =
        0 := by
      ext j; simp [Fin.castSucc_ne_last]
    have eB := hψB (Pi.single (Fin.last n) 1) r
    rw [hB, map_zero] at eB
    exact eB.symm
  let c₀ : k := c 0 0
  have hc_step' : ∀ (i j : ℕ) (hi : i + 1 < n + 1) (hj : j + 1 < n + 1),
      c ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ = c ⟨i, by omega⟩ ⟨j, by omega⟩ := fun i j hi hj ↦
    hc_step ⟨i, by omega⟩ ⟨j, by omega⟩
  have hc_diag : ∀ (i : ℕ) (hi : i < n + 1), c ⟨i, hi⟩ ⟨i, hi⟩ = c₀ := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [hc_step' i i hi hi]
      exact ih (by omega)
  have hc_lower : ∀ (j i : ℕ) (hi : i < n + 1) (hj : j < n + 1),
      j < i → c ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
    intro j
    induction j with
    | zero =>
      intro i hi _ hij
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact hc_top ⟨i', by omega⟩
    | succ j ih =>
      intro i hi hj hij
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      rw [hc_step' i' j hi hj]
      exact ih i' (by omega) (by omega) (by omega)
  have hc_upper : ∀ (d i j : ℕ) (hi : i < n + 1) (hj : j < n + 1),
      n - j = d → i < j → c ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
    intro d
    induction d with
    | zero =>
      intro i j hi hj hd hij
      have hjeq : (⟨j, hj⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by dsimp; omega)
      rw [hjeq]
      exact hc_bot ⟨i, by omega⟩
    | succ d ih =>
      intro i j hi hj hd hij
      have hi1 : i + 1 < n + 1 := by omega
      have hj1 : j + 1 < n + 1 := by omega
      rw [← hc_step' i j hi1 hj1]
      exact ih (i + 1) (j + 1) hi1 hj1 (by omega) (by omega)
  have hφ : ∀ u, φ u = c₀ • u := by
    intro u
    have hu : u = ∑ j : Fin (n + 1), u j • Pi.single j (1 : k) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    ext i
    conv_lhs => rw [hu, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · have := hc_diag i.val i.isLt
      change u i * c i i = c₀ * u i
      rw [Fin.eta] at this
      rw [this, mul_comm]
    · intro j _ hji
      change u j * c i j = 0
      rcases Nat.lt_trichotomy i.val j.val with hij | hij | hji'
      · have h0 := hc_upper (n - j.val) i.val j.val i.isLt j.isLt rfl hij
        rw [Fin.eta, Fin.eta] at h0
        rw [h0, mul_zero]
      · exact absurd (Fin.ext hij.symm) hji
      · have h0 := hc_lower j.val i.val i.isLt j.isLt hji'
        rw [Fin.eta, Fin.eta] at h0
        rw [h0, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨c₀, hφ, fun v ↦ ?_⟩
  have hψ : ψ v = c₀ • v := by
    ext r
    have h1 := hψA (Fin.cons (α := fun _ ↦ k) 0 v) r
    have h2 : (fun j : Fin n ↦ Fin.cons (α := fun _ ↦ k) 0 v j.succ) = v :=
      funext fun j ↦ by simp
    rw [h2, hφ] at h1
    simpa using h1
  ext r
  · exact congrFun (hF0_fst v) r
  · exact congrFun hψ r

theorem wMod_indecomposable {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.IsIndecomposableModule k[G] (WMod k hσ hτ hστ n) := by
  let ρ := wModRep k hσ hτ hστ n
  have hnt : Nontrivial (WMod k hσ hτ hστ n) :=
    ⟨⟨wV k hσ hτ hστ ⟨0, by omega⟩, 0, fun h ↦ by
      have h' := congrArg (fun x ↦ (ρ.asModuleEquiv x).2 ⟨0, by omega⟩) h
      dsimp [wV, ρ] at h'
      rw [LinearEquiv.apply_symm_apply, map_zero] at h'
      exfalso; simp at h'⟩⟩
  let u₀ : Fin (n + 1) → k := Pi.single 0 1
  let π : Module.End k[G] (WMod k hσ hτ hστ n) →+* k :=
    { toFun := fun F ↦ (ρ.asModuleEquiv (F (ρ.asModuleEquiv.symm (u₀, 0)))).1 0
      map_one' := by
        rw [one_apply_eq_self, LinearEquiv.apply_symm_apply]
        simp [u₀]
      map_zero' := by simp only [LinearMap.zero_apply, map_zero, Prod.fst_zero, Pi.zero_apply]
      map_add' := fun F₁ F₂ ↦ by rw [LinearMap.add_apply, map_add, Prod.fst_add, Pi.add_apply]
      map_mul' := fun F₁ F₂ ↦ by
        obtain ⟨c₁, hc₁u, hc₁v⟩ := wMod_end_structure k hσ hτ hστ n F₁
        obtain ⟨c₂, hc₂u, hc₂v⟩ := wMod_end_structure k hσ hτ hστ n F₂
        let F₁₀ := ρ.asModuleEquiv.toLinearMap ∘ₗ
          F₁.restrictScalars k ∘ₗ ρ.asModuleEquiv.symm.toLinearMap
        let F₂₀ := ρ.asModuleEquiv.toLinearMap ∘ₗ
          F₂.restrictScalars k ∘ₗ ρ.asModuleEquiv.symm.toLinearMap
        have hF₂ : (ρ.asModuleEquiv (F₂ (ρ.asModuleEquiv.symm (u₀, 0)))).1 0 = c₂ := by
          simpa [u₀] using congrFun (hc₂u u₀) 0
        have hF₁ : (ρ.asModuleEquiv (F₁ (ρ.asModuleEquiv.symm (u₀, 0)))).1 0 = c₁ := by
          simpa [u₀] using congrFun (hc₁u u₀) 0
        have hsplit : F₂₀ (u₀, 0) = (c₂ • u₀, 0) + (0, (F₂₀ (u₀, 0)).2) := by
          ext i
          · change (F₂₀ (u₀, 0)).1 i = c₂ * u₀ i + 0
            rw [add_zero]
            exact congrFun (hc₂u u₀) i
          · simp
        have h12 : (ρ.asModuleEquiv ((F₁ * F₂) (ρ.asModuleEquiv.symm (u₀, 0)))).1 0 = c₁ * c₂ := by
          change (F₁₀ (F₂₀ (u₀, 0))).1 0 = c₁ * c₂
          rw [hsplit, map_add, Prod.fst_add, hc₁v,
            show ((0 : Fin (n + 1) → k), c₁ • (F₂₀ (u₀, 0)).2).1 = 0 from rfl, add_zero,
            show (c₂ • u₀, (0 : Fin n → k)) = c₂ • (u₀, 0) by ext <;> simp,
            map_smul, show (c₂ • F₁₀ (u₀, 0)).1 = c₂ • (F₁₀ (u₀, 0)).1 from rfl, hc₁u u₀]
          simp [u₀, mul_comm]
        rw [h12, hF₁, hF₂] }
  have hsurj : Function.Surjective π := fun c ↦
    ⟨c • 1, by
      change (ρ.asModuleEquiv ((c • (1 : Module.End k[G] _))
        (ρ.asModuleEquiv.symm (u₀, 0)))).1 0 = c
      rw [LinearMap.smul_apply, one_apply_eq_self, map_smul, LinearEquiv.apply_symm_apply]
      simp [u₀]⟩
  have hker : ∀ F : Module.End k[G] (WMod k hσ hτ hστ n), π F = 0 → IsNilpotent F := by
    intro F hF
    obtain ⟨c, hcu, hcv⟩ := wMod_end_structure k hσ hτ hστ n F
    have hc0 : c = 0 := by
      have h1 := congrFun (hcu u₀) 0
      change (ρ.asModuleEquiv (F (ρ.asModuleEquiv.symm (u₀, 0)))).1 0 = c * u₀ 0 at h1
      simpa [u₀, π] using h1.symm.trans hF
    refine ⟨2, ?_⟩
    ext x
    rw [sq, mul_apply_eq_comp, LinearMap.zero_apply]
    let p := ρ.asModuleEquiv x
    apply ρ.asModuleEquiv.injective
    rw [map_zero]
    let F₀ := ρ.asModuleEquiv.toLinearMap ∘ₗ
      F.restrictScalars k ∘ₗ ρ.asModuleEquiv.symm.toLinearMap
    change F₀ (F₀ p) = 0
    have hF₀_split : F₀ p = (0, (F₀ (p.1, 0)).2) := by
      have hfst : (F₀ (p.1, 0)).1 = 0 := by rw [hcu p.1, hc0, zero_smul]
      have hsnd : F₀ (0, p.2) = 0 := by rw [hcv p.2, hc0, zero_smul, Prod.mk_zero_zero]
      calc F₀ p = F₀ ((p.1, 0) + (0, p.2)) := by rw [Prod.mk_add_mk, add_zero, zero_add]
        _ = F₀ (p.1, 0) + F₀ (0, p.2) := map_add _ _ _
        _ = F₀ (p.1, 0) := by rw [hsnd, add_zero]
        _ = (0, (F₀ (p.1, 0)).2) := Prod.ext hfst rfl
    rw [hF₀_split, hcv, hc0, zero_smul, Prod.mk_zero_zero]
  have _ : IsLocalRing (Module.End k[G] (WMod k hσ hτ hστ n)) :=
    isLocalRing_of_surjective_nilpotent_ker π hsurj hker
  exact TauCeti.isIndecomposableModule_of_isLocalRing_end

end WFamily

end Papers.arxiv_2507_11469
