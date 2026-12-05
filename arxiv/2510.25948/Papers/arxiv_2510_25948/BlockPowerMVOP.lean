module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Labriet, Lucia Morey, Luc Vinet,
   "Algebraic interpretation of discrete families of matrix valued orthogonal polynomials",
   arXiv:2510.25948 (v2), https://arxiv.org/abs/2510.25948. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2510_25948.GeneralMVOP

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Block-$n$ Power Construction

Formalization of Proposition `\label{prop:action-Pn-basis}` and Remark
`\label{eq:scalar-transition-coeff}` in Section 3 (*Algebraic interpretation for MVOPs*,
lines 496–549) of Labriet–Morey–Vinet, *Algebraic interpretation of discrete families of matrix
valued orthogonal polynomials* (`arXiv:2510.25948v2`):

1. Support bounds and corner entries for powers of scalar symmetric tridiagonal operators
   (`tridiagonal_pow_support_and_lower_corner`).
2. Finite-rank and countable-rank block-$n$ power actions (`action_pow_on_block_bases_fin`,
   `action_pow_on_block_bases_nat`), plus weak-eigenvector transition recurrence
   (`matInner_pow_nat_recurrence`) bridging linear-core operators to $\ell^2(\mathbb{N})$
   eigenbases.
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open Matrix
open scoped ComplexConjugate InnerProductSpace Matrix.Module

section PowerActionAndAlternant

/-- Support and corner-entry induction for iterates `P^m` of a scalar symmetric tridiagonal
operator `P (ket s) = star (a (s + 1)) • ket (s + 1) + (b s : ℂ) • ket s + a s • ket (s - 1)`. -/
theorem tridiagonal_pow_support_and_lower_corner {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (P : V →ₗ[ℂ] V)
    (ket : ℕ → V) (c : ℕ → ℝ) (hzero : ∀ r s : ℕ, r ≠ s → ⟪ket r, ket s⟫_ℂ = 0)
    (hdiag : ∀ r : ℕ, ⟪ket r, ket r⟫_ℂ = (c r : ℂ))
    (a : ℕ → ℂ) (b : ℕ → ℝ)
    (hP : ∀ s : ℕ, P (ket s) = star (a (s + 1)) • ket (s + 1) + (b s : ℂ) • ket s +
      (if 0 < s then a s • ket (s - 1) else 0)) :
    (∀ m r s : ℕ, (r + m < s ∨ s + m < r) → ⟪ket r, (P ^ m) (ket s)⟫_ℂ = 0) ∧
    (∀ m s : ℕ, m ≤ s → c (s - m) = 1 →
      ⟪ket (s - m), (P ^ m) (ket s)⟫_ℂ = ∏ i ∈ Finset.range m, a (s - i)) := by
  have h0 : ∀ m r s : ℕ, (r + m < s ∨ s + m < r) → ⟪ket r, (P ^ m) (ket s)⟫_ℂ = 0 := by
    intro m
    induction m with
    | zero =>
      intro r s hrs
      have hne : r ≠ s := by omega
      simpa using hzero r s hne
    | succ m ih =>
      intro r s hrs
      rw [pow_succ, mul_apply_eq_comp, hP s, map_add, map_add, map_smul, map_smul,
        inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
      have t1 : ⟪ket r, (P ^ m) (ket (s + 1))⟫_ℂ = 0 := by
        apply ih r (s + 1); rcases hrs with h | h <;> omega
      have t2 : ⟪ket r, (P ^ m) (ket s)⟫_ℂ = 0 := by
        apply ih r s; rcases hrs with h | h <;> omega
      have t3 : ⟪ket r, (P ^ m) (if 0 < s then a s • ket (s - 1) else 0)⟫_ℂ = 0 := by
        split_ifs with hs
        · rw [map_smul, inner_smul_right, ih r (s - 1) (by rcases hrs with h | h <;> omega),
            mul_zero]
        · simp
      rw [t1, t2, t3]
      simp
  refine ⟨h0, fun m ↦ ?_⟩
  induction m with
  | zero =>
    intro s _ hc
    rw [Nat.sub_zero] at hc
    have hdiag' := hdiag s
    rw [hc] at hdiag'
    simpa using hdiag'
  | succ m ih =>
    intro s hms hc
    rw [pow_succ, mul_apply_eq_comp, hP s, map_add, map_add, map_smul, map_smul,
      inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
    have t1 : ⟪ket (s - (m + 1)), (P ^ m) (ket (s + 1))⟫_ℂ = 0 := by
      apply h0 m (s - (m + 1)) (s + 1); left; omega
    have t2 : ⟪ket (s - (m + 1)), (P ^ m) (ket s)⟫_ℂ = 0 := by
      apply h0 m (s - (m + 1)) s; left; omega
    have hs0 : 0 < s := by omega
    rw [t1, t2, mul_zero, mul_zero, zero_add, zero_add]
    simp only [hs0, ↓reduceIte, map_smul, inner_smul_right]
    have hsm : m ≤ s - 1 := by omega
    have hc' : c ((s - 1) - m) = 1 := by
      rwa [show s - 1 - m = s - (m + 1) by omega]
    have ihs := ih (s - 1) hsm hc'
    have hsub : (s - 1) - m = s - (m + 1) := by omega
    have hprod : ∏ x ∈ Finset.range m, a (s - 1 - x) =
        ∏ x ∈ Finset.range m, a (s - (x + 1)) :=
      Finset.prod_congr rfl fun x _ ↦ by rw [show s - 1 - x = s - (x + 1) by omega]
    rw [← hsub, ihs, Finset.prod_range_succ', Nat.sub_zero, hprod]
    ring

private lemma action_pow_fin_raw_tridiag {n N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Pn : (Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V))
    (e : Module.Basis (Fin (N + 1)) (Matrix (Fin n) (Fin n) ℂ) (Fin n → V))
    (he_orth : IsMatOrthonormal (n := n) e) (hPnSelf : IsMatSelfAdjoint (n := n) Pn)
    (hzero_off : ∀ (k m : Fin (N + 1)), k.1 + 1 < m.1 ∨ m.1 + 1 < k.1 →
      matInner (n := n) (Pn (e k)) (e m) = 0) :
    let A : Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦
      if 0 < k.1 then matInner (n := n) (Pn (e k)) (e ⟨k.1 - 1, by omega⟩) else 0
    let B : Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦ matInner (n := n) (Pn (e k)) (e k)
    IsMatTridiagonalFin Pn e A B ∧ ∀ k : Fin (N + 1), B k = (B k)ᴴ := by
  intro A B
  have hrepr : ∀ x : Fin n → V, x = ∑ m : Fin (N + 1), matInner (n := n) x (e m) • e m := by
    intro x
    have hm := e.linearCombination_repr x
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hm
    have hc : ∀ m : Fin (N + 1), e.repr x m = matInner (n := n) x (e m) := fun m ↦ by
      have hinner : matInner (n := n) (∑ j : Fin (N + 1), e.repr x j • e j) (e m) = e.repr x m := by
        rw [matInner_sum_left, Finset.sum_eq_single m]
        · rw [smul_matInner, he_orth.2 m, mul_one]
        · intro j _ hjm; rw [smul_matInner, he_orth.1 hjm, mul_zero]
        · intro hm'; exact absurd (Finset.mem_univ m) hm'
      rw [← hinner, hm]
    conv_lhs => rw [← hm]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hc m]
  have hraw : IsRawTridiagonalFin Pn e
      (fun k ↦ if hk : k.1 + 1 ≤ N then
        matInner (n := n) (Pn (e k)) (e ⟨k.1 + 1, by omega⟩) else 0)
      B A := by
    intro k
    conv_lhs => rw [hrepr (Pn (e k))]
    have hsum : (∑ m : Fin (N + 1), matInner (n := n) (Pn (e k)) (e m) • e m) =
        (if hk : k.1 + 1 ≤ N then
          matInner (n := n) (Pn (e k)) (e ⟨k.1 + 1, by omega⟩) • e ⟨k.1 + 1, by omega⟩ else 0) +
        matInner (n := n) (Pn (e k)) (e k) • e k +
        (if hk0 : 0 < k.1 then
          matInner (n := n) (Pn (e k)) (e ⟨k.1 - 1, by omega⟩) • e ⟨k.1 - 1, by omega⟩ else 0) := by
      have hsplit : ∀ m : Fin (N + 1),
          matInner (n := n) (Pn (e k)) (e m) • e m =
            (if m.1 = k.1 + 1 ∨ m = k ∨ m.1 + 1 = k.1 then
              matInner (n := n) (Pn (e k)) (e m) • e m else 0) := by
        intro m
        split_ifs with hm
        · rfl
        · rw [hzero_off k m (by
            by_contra hnot
            push Not at hnot
            have : m.1 = k.1 + 1 ∨ m = k ∨ m.1 + 1 = k.1 := by
              rcases lt_trichotomy m.1 k.1 with hlt | heq | hgt
              · right; right; omega
              · right; left; exact Fin.ext heq
              · left; omega
            exact hm this), zero_smul]
      rw [Finset.sum_congr rfl (fun m _ ↦ hsplit m)]
      have hsub : ∀ f : Fin (N + 1) → (Fin n → V),
          (∑ m : Fin (N + 1), if m.1 = k.1 + 1 ∨ m = k ∨ m.1 + 1 = k.1 then f m else 0) =
          (if hk : k.1 + 1 ≤ N then f ⟨k.1 + 1, by omega⟩ else 0) + f k +
            (if hk0 : 0 < k.1 then f ⟨k.1 - 1, by omega⟩ else 0) := by
        intro f
        rw [← Finset.sum_filter]
        have hpart : (Finset.univ.filter fun m : Fin (N + 1) ↦
            m.1 = k.1 + 1 ∨ m = k ∨ m.1 + 1 = k.1) =
            (if hk : k.1 + 1 ≤ N then {⟨k.1 + 1, by omega⟩} else ∅) ∪
            ({k} ∪ if hk0 : 0 < k.1 then {⟨k.1 - 1, by omega⟩} else ∅) := by
          ext m
          by_cases hk : k.1 + 1 ≤ N <;> by_cases hk0 : 0 < k.1 <;>
            simp [hk, hk0, Fin.ext_iff] <;> omega
        rw [hpart, Finset.sum_union, Finset.sum_union]
        · split_ifs with hk hk0 <;> simp [add_assoc]
        · rw [Finset.disjoint_singleton_left]
          split_ifs with hk0
          · simp [Fin.ext_iff]; omega
          · simp
        · rw [Finset.disjoint_union_right]
          constructor
          · split_ifs with hk
            · rw [Finset.disjoint_singleton]; simp [Fin.ext_iff]
            · exact Finset.disjoint_empty_left _
          · split_ifs with hk hk0
            · rw [Finset.disjoint_singleton]; simp [Fin.ext_iff]; omega
            · exact Finset.disjoint_empty_right _
            · exact Finset.disjoint_empty_left _
            · exact Finset.disjoint_empty_left _
      rw [hsub]
    rw [hsum]
    dsimp only
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) ?_
    · split_ifs with hk <;> rfl
    · split_ifs with hk0
      · simp only [A, hk0, ↓reduceIte]
      · rfl
  exact tridiagonalFin_of_isMatSelfAdjoint e he_orth hPnSelf hraw

private lemma action_pow_fin_upper_unit {n N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (P : V →ₗ[ℂ] V)
    (ketExt : ℕ → V) (c : ℕ → ℝ) (aExt : ℕ → ℂ) (a : ℕ → ℂ)
    (ha_pos : ∀ k, 1 ≤ k → k < n * (N + 1) → a k ≠ 0)
    (haExt : ∀ s < n * (N + 1), aExt s = a s)
    (hcExt : ∀ s < n * (N + 1), c s = 1)
    (hsupp : ∀ m r s : ℕ, r + m < s ∨ s + m < r → ⟪ketExt r, (P ^ m) (ketExt s)⟫_ℂ = 0)
    (hcorn : ∀ m s : ℕ, m ≤ s → c (s - m) = 1 →
      ⟪ketExt (s - m), (P ^ m) (ketExt s)⟫_ℂ = ∏ i ∈ Finset.range m, aExt (s - i))
    (e : Module.Basis (Fin (N + 1)) (Matrix (Fin n) (Fin n) ℂ) (Fin n → V))
    (he_entry : ∀ (k : Fin (N + 1)) (i : Fin n), e k i = ketExt (n * k.1 + i.1))
    (k : Fin (N + 1)) (hk1 : 1 ≤ k.1) :
    let A := if 0 < k.1 then
      matInner (n := n) (((P ^ n).mapMatrixModule (Fin n)) (e k)) (e ⟨k.1 - 1, by omega⟩) else 0
    (∀ r c : Fin n, c.1 < r.1 → A r c = 0) ∧
    (∀ r : Fin n, A r r = ∏ i ∈ Finset.range n, a (n * k.1 + r.1 - i)) ∧
    IsUnit A := by
  intro A
  have hk0 : 0 < k.1 := by omega
  have htri : ∀ r c : Fin n, c.1 < r.1 → A r c = 0 := by
    intro r c hcr
    simp only [A, hk0, ↓reduceIte]
    change ⟪e ⟨k.1 - 1, by omega⟩ c, (P ^ n) (e k r)⟫_ℂ = 0
    rw [he_entry ⟨k.1 - 1, by omega⟩ c, he_entry k r]
    apply hsupp n (n * (k.1 - 1) + c.1) (n * k.1 + r.1)
    left
    have hmul : n * (k.1 - 1) + n = n * k.1 := by
      have : k.1 = (k.1 - 1) + 1 := by omega
      conv_rhs => rw [this, mul_add, mul_one]
    omega
  have hdiag_entry : ∀ r : Fin n, A r r = ∏ i ∈ Finset.range n, a (n * k.1 + r.1 - i) := by
    intro r
    simp only [A, hk0, ↓reduceIte]
    change ⟪e ⟨k.1 - 1, by omega⟩ r, (P ^ n) (e k r)⟫_ℂ = _
    rw [he_entry ⟨k.1 - 1, by omega⟩ r, he_entry k r]
    have hsub : n * k.1 + r.1 - n = n * (k.1 - 1) + r.1 := by
      have : k.1 = (k.1 - 1) + 1 := by omega
      (conv_lhs => rw [this, mul_add, mul_one])
      omega
    rw [← hsub]
    have hle : n ≤ n * k.1 + r.1 := by nlinarith
    have hbound : n * k.1 + r.1 < n * (N + 1) := by nlinarith [k.2, r.2]
    rw [hcorn n (n * k.1 + r.1) hle (hcExt _ (by omega))]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    exact haExt _ (by omega)
  have hunit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hbt : A.BlockTriangular id := fun r c hcr ↦ htri r c hcr
    rw [hbt.det]
    refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_)
    rw [Matrix.det_toSquareBlock_id, hdiag_entry r]
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    have hbound : n * k.1 + r.1 < n * (N + 1) := by nlinarith [k.2, r.2]
    apply ha_pos
    · have : n ≤ n * k.1 := by nlinarith
      omega
    · omega
  exact ⟨htri, hdiag_entry, hunit⟩

/-- Proposition `\label{prop:action-Pn-basis}` (finite rank): for an orthonormal `ℂ`-basis
`ket : Fin (n * (N + 1)) → V` and a symmetric tridiagonal operator `P`, `G(P^n)` acts on `(Φ_j)`
with diagonal eigenvalues `diag(μ_{nj}^n, …, μ_{nj+n-1}^n)` and tridiagonally on `(e_k)` with
Hermitian `B_k` and upper triangular invertible `A_k`. -/
theorem action_pow_on_block_bases_fin {n N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ket : Module.Basis (Fin (n * (N + 1))) ℂ V) (hket : Orthonormal ℂ ket)
    (P : V →ₗ[ℂ] V) (hPsym : P.IsSymmetric)
    (a : ℕ → ℂ) (b : ℕ → ℝ) (ha_pos : ∀ k, 1 ≤ k → k < n * (N + 1) → a k ≠ 0)
    (hP : ∀ s : Fin (n * (N + 1)),
      P (ket s) =
        (if hs1 : s.1 + 1 < n * (N + 1) then
          star (a (s.1 + 1)) • ket ⟨s.1 + 1, hs1⟩ else 0) +
        (b s.1 : ℂ) • ket s +
        (if hs0 : 0 < s.1 then a s.1 • ket ⟨s.1 - 1, by omega⟩ else 0))
    (φ : Module.Basis (Fin (n * (N + 1))) ℂ V) (μ : Fin (n * (N + 1)) → ℂ)
    (hφ : ∀ j, P (φ j) = μ j • φ j) :
    let idxEquiv : (Fin (N + 1) × Fin n) ≃ Fin (n * (N + 1)) :=
      finProdFinEquiv.trans (finCongr (mul_comm (N + 1) n))
    let e : Module.Basis (Fin (N + 1)) (Matrix (Fin n) (Fin n) ℂ) (Fin n → V) :=
      complexBasisToModuleBasis (ket.reindex idxEquiv.symm)
    let Φ : Module.Basis (Fin (N + 1)) (Matrix (Fin n) (Fin n) ℂ) (Fin n → V) :=
      complexBasisToModuleBasis (φ.reindex idxEquiv.symm)
    let Pn := (P ^ n).mapMatrixModule (Fin n)
    let A : Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦
      if hk : 0 < k.1 then matInner (n := n) (Pn (e k)) (e ⟨k.1 - 1, by omega⟩) else 0
    let B : Fin (N + 1) → Matrix (Fin n) (Fin n) ℂ := fun k ↦
      matInner (n := n) (Pn (e k)) (e k)
    IsMatSelfAdjoint (n := n) Pn ∧
    (∀ j : Fin (N + 1), Pn (Φ j) =
      Matrix.diagonal (fun i ↦ μ (idxEquiv (j, i)) ^ n) • Φ j) ∧
    IsMatTridiagonalFin Pn e A B ∧
    (∀ k : Fin (N + 1), B k = (B k)ᴴ) ∧
    (∀ k : Fin (N + 1), 1 ≤ k.1 →
      (∀ r c : Fin n, c.1 < r.1 → A k r c = 0) ∧
      (∀ r : Fin n, A k r r = ∏ i ∈ Finset.range n, a (n * k.1 + r.1 - i)) ∧
      IsUnit (A k)) := by
  intro idxEquiv e Φ Pn A B
  have hPnsym : (P ^ n).IsSymmetric := by
    have hpow : ∀ m : ℕ, (P ^ m).IsSymmetric := by
      intro m
      induction m with
      | zero => intro x y; simp
      | succ m ih =>
        intro x y
        conv_lhs => rw [pow_succ, mul_apply_eq_comp]
        conv_rhs => rw [pow_succ', mul_apply_eq_comp]
        rw [ih, hPsym]
    exact hpow n
  have hPnSelf : IsMatSelfAdjoint (n := n) Pn :=
    isMatAdjoint_mapMatrixModule (fun x y ↦ hPnsym x y)
  have hHeig : ∀ j : Fin (N + 1), Pn (Φ j) =
      Matrix.diagonal (fun i ↦ μ (idxEquiv (j, i)) ^ n) • Φ j := by
    intro j
    have hpow_eig : ∀ m : ℕ, ∀ s, (P ^ m) (φ s) = μ s ^ m • φ s := by
      intro m s
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, mul_apply_eq_comp, hφ s, map_smul, ih, smul_smul, pow_succ']
    ext i
    simp only [Pn, LinearMap.mapMatrixModule_apply, LinearMap.compLeft_apply, Function.comp_apply,
      Φ, complexBasisToModuleBasis_apply, Module.Basis.coe_reindex, Equiv.symm_symm,
      Matrix.Module.smul_apply, Matrix.diagonal_apply]
    simpa [ite_smul, zero_smul] using hpow_eig n (idxEquiv (j, i))
  let ketExt : ℕ → V := fun s ↦ if hs : s < n * (N + 1) then ket ⟨s, hs⟩ else 0
  let c : ℕ → ℝ := fun s ↦ if s < n * (N + 1) then 1 else 0
  let aExt : ℕ → ℂ := fun s ↦ if s < n * (N + 1) then a s else 0
  let bExt : ℕ → ℝ := fun s ↦ if s < n * (N + 1) then b s else 0
  have hketExt_orth : ∀ r s : ℕ, r ≠ s → ⟪ketExt r, ketExt s⟫_ℂ = 0 := fun r s hrs ↦ by
    dsimp only [ketExt]
    split_ifs with hr hs
    · rw [orthonormal_iff_ite.mp hket ⟨r, hr⟩ ⟨s, hs⟩]
      simp [show (⟨r, hr⟩ : Fin (n * (N + 1))) ≠ ⟨s, hs⟩ from fun h ↦ hrs (congrArg Fin.val h)]
    · simp
    · simp
    · simp
  have hketExt_diag : ∀ r : ℕ, ⟪ketExt r, ketExt r⟫_ℂ = (c r : ℂ) := fun r ↦ by
    dsimp only [ketExt, c]
    split_ifs with hr
    · simpa using orthonormal_iff_ite.mp hket ⟨r, hr⟩ ⟨r, hr⟩
    · simp
  have hPExt : ∀ s : ℕ, P (ketExt s) =
      star (aExt (s + 1)) • ketExt (s + 1) + (bExt s : ℂ) • ketExt s +
      (if 0 < s then aExt s • ketExt (s - 1) else 0) := fun s ↦ by
    by_cases hs : s < n * (N + 1)
    · have h1 : star (aExt (s + 1)) • ketExt (s + 1) =
          if hs1 : s + 1 < n * (N + 1) then star (a (s + 1)) • ket ⟨s + 1, hs1⟩ else 0 := by
        split_ifs with hs1 <;> simp [aExt, ketExt, hs1]
      have h2 : (if 0 < s then aExt s • ketExt (s - 1) else 0) =
          if hs0 : 0 < s then a s • ket ⟨s - 1, by omega⟩ else 0 := by
        split_ifs with hs0
        · simp [aExt, ketExt, show s - 1 < n * (N + 1) by omega, hs]
        · rfl
      simp only [ketExt, bExt, hs, ↓reduceDIte]
      rw [h1, h2, hP ⟨s, hs⟩]
      rfl
    · have hk0 : ketExt s = 0 := dite_eq_right fun h ↦ absurd h hs
      have hk1 : ketExt (s + 1) = 0 := dite_eq_right fun h ↦ absurd (by omega) hs
      have ha0 : aExt s = 0 := ite_eq_right fun h ↦ absurd h hs
      rw [hk0, hk1, ha0, map_zero, smul_zero, smul_zero, zero_add, zero_add]
      split_ifs
      · exact (zero_smul ℂ _).symm
      · rfl
  obtain ⟨hsupp, hcorn⟩ := tridiagonal_pow_support_and_lower_corner P ketExt c hketExt_orth
    hketExt_diag aExt bExt hPExt
  have he_orth : IsMatOrthonormal (n := n) e := by
    rw [isMatOrthonormal_complexBasisToModuleBasis_iff, orthonormal_iff_ite]
    intro p q
    simp only [Module.Basis.coe_reindex, Function.comp_apply, Equiv.symm_symm]
    simpa [idxEquiv.injective.eq_iff] using
      orthonormal_iff_ite.mp hket (idxEquiv p) (idxEquiv q)
  have he_entry : ∀ (k : Fin (N + 1)) (i : Fin n), e k i = ketExt (n * k.1 + i.1) := fun k i ↦ by
    have hk_bound : n * k.1 + i.1 < n * (N + 1) := by nlinarith [k.2, i.2]
    have hidx : (idxEquiv (k, i)).1 = n * k.1 + i.1 := by
      simp [idxEquiv, finProdFinEquiv, mul_comm n k.1, add_comm]
    simp only [e, complexBasisToModuleBasis_apply, Module.Basis.coe_reindex, Function.comp_apply,
      Equiv.symm_symm, ketExt, hk_bound, ↓reduceDIte]
    exact congrArg ket (Fin.ext hidx)
  have hzero_off : ∀ (k m : Fin (N + 1)), k.1 + 1 < m.1 ∨ m.1 + 1 < k.1 →
      matInner (n := n) (Pn (e k)) (e m) = 0 := fun k m hkm ↦ by
    ext r s
    rw [matInner_fun_apply]
    change ⟪e m s, (P ^ n) (e k r)⟫_ℂ = 0
    rw [he_entry k r, he_entry m s]
    apply hsupp n (n * m.1 + s.1) (n * k.1 + r.1)
    rcases hkm with h | h
    · right; have := r.2; have := s.2; nlinarith
    · left; have := r.2; have := s.2; nlinarith
  obtain ⟨htrid, hB⟩ := action_pow_fin_raw_tridiag Pn e he_orth hPnSelf hzero_off
  refine ⟨hPnSelf, hHeig, htrid, hB, fun k hk1 ↦ ?_⟩
  exact action_pow_fin_upper_unit P ketExt c aExt a ha_pos
    (fun s hs ↦ by simp only [aExt, hs, ↓reduceIte])
    (fun s hs ↦ by simp only [c, hs, ↓reduceIte]) hsupp hcorn e he_entry k hk1

private lemma action_pow_nat_raw_tridiag {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (Pn : (Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V))
    (e : Module.Basis ℕ (Matrix (Fin n) (Fin n) ℂ) (Fin n → V))
    (he_orth : IsMatOrthonormal (n := n) e) (hPnSelf : IsMatSelfAdjoint (n := n) Pn)
    (hzero_off : ∀ k m : ℕ, k + 1 < m ∨ m + 1 < k → matInner (n := n) (Pn (e k)) (e m) = 0) :
    let A : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦
      if 0 < k then matInner (n := n) (Pn (e k)) (e (k - 1)) else 0
    let B : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦ matInner (n := n) (Pn (e k)) (e k)
    IsMatTridiagonalNat Pn e A B ∧ ∀ k : ℕ, B k = (B k)ᴴ := by
  intro A B
  have hraw : IsRawTridiagonalNat Pn e
      (fun k ↦ matInner (n := n) (Pn (e k)) (e (k + 1))) B A := by
    intro k
    have hrepr : ∀ x : Fin n → V, ∀ m : ℕ, e.repr x m = matInner (n := n) x (e m) := by
      intro x m
      have hm := e.linearCombination_repr x
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hm
      have hinner : matInner (n := n) x (e m) =
          ∑ r ∈ (e.repr x).support, e.repr x r * matInner (n := n) (e r) (e m) := by
        conv_lhs => rw [← hm]
        simp only [matInner_sum_left, smul_matInner]
      rw [hinner]
      by_cases hmem : m ∈ (e.repr x).support
      · rw [Finset.sum_eq_single m]
        · rw [he_orth.2 m, mul_one]
        · intro r _ hrm; rw [he_orth.1 hrm, mul_zero]
        · intro hm'; exact absurd hmem hm'
      · rw [Finsupp.notMem_support_iff.mp hmem]
        symm
        exact Finset.sum_eq_zero fun r hr ↦ by
          have hrm : r ≠ m := fun h ↦ hmem (h ▸ hr)
          rw [he_orth.1 hrm, mul_zero]
    let suppFin : Finset ℕ := insert (k + 1) (insert k (if 0 < k then {k - 1} else ∅))
    have hsub : (e.repr (Pn (e k))).support ⊆ suppFin := by
      intro m hm
      have hne0 : matInner (n := n) (Pn (e k)) (e m) ≠ 0 := by
        rw [← hrepr]
        exact Finsupp.mem_support_iff.mp hm
      have hnot : ¬ (k + 1 < m ∨ m + 1 < k) := fun h ↦ hne0 (hzero_off k m h)
      simp only [suppFin]
      by_cases h0 : 0 < k
      · simp only [h0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
        omega
      · simp only [h0, ↓reduceIte, Finset.mem_insert, Finset.notMem_empty, or_false]
        omega
    have hxp : Pn (e k) = ∑ m ∈ suppFin, matInner (n := n) (Pn (e k)) (e m) • e m := by
      have hm := e.linearCombination_repr (Pn (e k))
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hm
      conv_lhs => rw [← hm]
      rw [Finset.sum_congr rfl fun m _ ↦ by rw [hrepr]]
      refine Finset.sum_subset hsub fun m _ hm' ↦ ?_
      rw [← hrepr, Finsupp.notMem_support_iff.mp hm', zero_smul]
    rw [hxp]
    dsimp only [suppFin]
    rw [Finset.sum_insert (by
        split_ifs
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        · simp),
      Finset.sum_insert (by
        split_ifs
        · simp only [Finset.mem_singleton]
          omega
        · simp)]
    split_ifs with hk0
    · simp only [Finset.sum_singleton, B, A, hk0, ↓reduceIte]
      abel
    · simp only [Finset.sum_empty, add_zero, B]
  exact tridiagonalNat_of_isMatSelfAdjoint e he_orth hPnSelf hraw

/-- Proposition `\label{prop:action-Pn-basis}` (countable rank): for a countable orthonormal
`ℂ`-basis `ket : Module.Basis ℕ ℂ V` and a symmetric tridiagonal linear endomorphism `P`,
`G(P^n)` is self-adjoint on `Fin n → V` and acts tridiagonally on
`e = complexNatBasisToModuleBasis ket` with Hermitian `B_k` and upper triangular invertible `A_k`.
-/
theorem action_pow_on_block_bases_nat {n : ℕ} [NeZero n] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ket : Module.Basis ℕ ℂ V) (hket : Orthonormal ℂ ket)
    (P : V →ₗ[ℂ] V) (hPsym : P.IsSymmetric)
    (a : ℕ → ℂ) (b : ℕ → ℝ) (ha_pos : ∀ k, 1 ≤ k → a k ≠ 0)
    (hP : ∀ s : ℕ,
      P (ket s) =
        star (a (s + 1)) • ket (s + 1) + (b s : ℂ) • ket s +
        (if 0 < s then a s • ket (s - 1) else 0)) :
    let e : Module.Basis ℕ (Matrix (Fin n) (Fin n) ℂ) (Fin n → V) :=
      complexNatBasisToModuleBasis ket
    let Pn := (P ^ n).mapMatrixModule (Fin n)
    let A : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦
      if 0 < k then matInner (n := n) (Pn (e k)) (e (k - 1)) else 0
    let B : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦
      matInner (n := n) (Pn (e k)) (e k)
    IsMatSelfAdjoint (n := n) Pn ∧
    IsMatTridiagonalNat Pn e A B ∧
    (∀ k : ℕ, B k = (B k)ᴴ) ∧
    (∀ k : ℕ, 1 ≤ k →
      (∀ r c : Fin n, c.1 < r.1 → A k r c = 0) ∧
      (∀ r : Fin n, A k r r = ∏ i ∈ Finset.range n, a (n * k + r.1 - i)) ∧
      IsUnit (A k)) := by
  intro e Pn A B
  have hPnsym : (P ^ n).IsSymmetric := by
    have hpow : ∀ m : ℕ, (P ^ m).IsSymmetric := by
      intro m
      induction m with
      | zero => intro x y; simp
      | succ m ih =>
        intro x y
        conv_lhs => rw [pow_succ, mul_apply_eq_comp]
        conv_rhs => rw [pow_succ', mul_apply_eq_comp]
        rw [ih, hPsym]
    exact hpow n
  have hPnSelf : IsMatSelfAdjoint (n := n) Pn :=
    (isMatSelfAdjoint_mapMatrixModule_iff (n := n) (P ^ n)).mpr hPnsym
  have hket_orth : ∀ r s : ℕ, r ≠ s → ⟪ket r, ket s⟫_ℂ = 0 :=
    fun r s hrs ↦ by simpa [hrs] using orthonormal_iff_ite.mp hket r s
  have hket_diag : ∀ r : ℕ, ⟪ket r, ket r⟫_ℂ = (1 : ℝ) :=
    fun r ↦ by simpa using orthonormal_iff_ite.mp hket r r
  obtain ⟨hsupp, hcorn⟩ := tridiagonal_pow_support_and_lower_corner P ket (fun _ ↦ 1) hket_orth
    hket_diag a b hP
  have he_orth : IsMatOrthonormal (n := n) e := by
    rw [isMatOrthonormal_iff]
    intro i j
    ext r s
    rw [matInner_fun_apply, complexNatBasisToModuleBasis_apply, complexNatBasisToModuleBasis_apply,
      orthonormal_iff_ite.mp hket]
    by_cases hij : i = j
    · subst hij
      by_cases hrs : r = s
      · subst hrs; simp
      · have hne' : s.1 ≠ r.1 := Fin.val_ne_of_ne (Ne.symm hrs)
        simp [hrs, hne']
    · have hne : n * j + s.1 ≠ n * i + r.1 := by
        intro h
        apply hij
        have := congrArg (natBlockEquiv n).symm h
        have ha : natBlockEquiv n (i, r) = n * i + r.1 := rfl
        have hb : natBlockEquiv n (j, s) = n * j + s.1 := rfl
        rw [← ha, ← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
        exact (Prod.mk.inj this).1.symm
      simp [hij, hne]
  have hzero_off : ∀ k m : ℕ, k + 1 < m ∨ m + 1 < k →
      matInner (n := n) (Pn (e k)) (e m) = 0 := by
    intro k m hkm
    ext r s
    simp only [Pn, matInner_fun_apply, LinearMap.mapMatrixModule_apply, LinearMap.compLeft_apply,
      Function.comp_apply, e, complexNatBasisToModuleBasis_apply]
    change ⟪ket (n * m + s.1), (P ^ n) (ket (n * k + r.1))⟫_ℂ = 0
    apply hsupp n (n * m + s.1) (n * k + r.1)
    rcases hkm with h | h
    · right; have := r.2; have := s.2; nlinarith
    · left; have := r.2; have := s.2; nlinarith
  obtain ⟨htrid, hB⟩ := action_pow_nat_raw_tridiag Pn e he_orth hPnSelf hzero_off
  refine ⟨hPnSelf, htrid, hB, fun k hk1 ↦ ?_⟩
  have hk0 : 0 < k := by omega
  have htri : ∀ r c : Fin n, c.1 < r.1 → A k r c = 0 := by
    intro r c hcr
    simp only [A, hk0, ↓reduceIte, matInner_fun_apply, Pn, LinearMap.mapMatrixModule_apply,
      LinearMap.compLeft_apply, Function.comp_apply, e, complexNatBasisToModuleBasis_apply]
    change ⟪ket (n * (k - 1) + c.1), (P ^ n) (ket (n * k + r.1))⟫_ℂ = 0
    apply hsupp n (n * (k - 1) + c.1) (n * k + r.1)
    left
    have hmul : n * (k - 1) + n = n * k := by
      have : k = (k - 1) + 1 := by omega
      conv_rhs => rw [this, mul_add, mul_one]
    omega
  have hdiag_entry : ∀ r : Fin n, A k r r = ∏ i ∈ Finset.range n, a (n * k + r.1 - i) := by
    intro r
    simp only [A, hk0, ↓reduceIte, matInner_fun_apply, Pn, LinearMap.mapMatrixModule_apply,
      LinearMap.compLeft_apply, Function.comp_apply, e, complexNatBasisToModuleBasis_apply]
    change ⟪ket (n * (k - 1) + r.1), (P ^ n) (ket (n * k + r.1))⟫_ℂ = _
    have hsub : n * k + r.1 - n = n * (k - 1) + r.1 := by
      have : k = (k - 1) + 1 := by omega
      (conv_lhs => rw [this, mul_add, mul_one])
      omega
    rw [← hsub]
    have hle : n ≤ n * k + r.1 := by nlinarith
    exact hcorn n (n * k + r.1) hle rfl
  have hunit : IsUnit (A k) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hbt : (A k).BlockTriangular id := fun r c hcr ↦ htri r c hcr
    rw [hbt.det]
    refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_)
    rw [Matrix.det_toSquareBlock_id, hdiag_entry r]
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    apply ha_pos
    have : n ≤ n * k := by nlinarith
    omega
  exact ⟨htri, hdiag_entry, hunit⟩

/-- Weak-eigenvector transition recurrence bridging an operator `P` on an algebraic basis `ket`
(embedded via `ι : V →ₗ[ℂ] W`) to a Hilbert-space family `φ : ℕ → W` satisfying
`⟪φ j, ι (P (ket s))⟫_ℂ = star (μ j) * ⟪φ j, ι (ket s)⟫_ℂ`. -/
theorem matInner_pow_nat_recurrence {n : ℕ} [NeZero n] {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (ι : V →ₗ[ℂ] W) (ket : Module.Basis ℕ ℂ V) (P : V →ₗ[ℂ] V)
    (A B : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (htrid : IsMatTridiagonalNat ((P ^ n).mapMatrixModule (Fin n))
      (complexNatBasisToModuleBasis ket) A B)
    (φ : ℕ → W) (μ : ℕ → ℂ)
    (hφ : ∀ s j : ℕ, ⟪φ j, ι (P (ket s))⟫_ℂ = star (μ j) * ⟪φ j, ι (ket s)⟫_ℂ)
    (j k : ℕ) :
    let eMod : ℕ → Fin n → W := fun m i ↦ ι (complexNatBasisToModuleBasis ket m i)
    let φMod : ℕ → Fin n → W := fun r i ↦ φ (n * r + i.1)
    let αj : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i : Fin n ↦ μ (n * j + i.1) ^ n
    (A (k + 1))ᴴ * matInner (n := n) (eMod (k + 1)) (φMod j) +
      B k * matInner (n := n) (eMod k) (φMod j) +
      (if 0 < k then A k * matInner (n := n) (eMod (k - 1)) (φMod j) else 0) =
      matInner (n := n) (eMod k) (φMod j) * αjᴴ := by
  intro eMod φMod αj
  have hlin_step : ∀ u : V, ∀ r : ℕ, ⟪φ r, ι (P u)⟫_ℂ = star (μ r) * ⟪φ r, ι u⟫_ℂ := by
    intro u r
    have hu := ket.linearCombination_repr u
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hu
    conv_lhs => rw [← hu, map_sum]
    conv_rhs => rw [← hu]
    simp only [map_sum, LinearMap.map_smul, inner_sum, inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hφ s r]
    ring
  have hlin_pow : ∀ m : ℕ, ∀ u : V, ∀ r : ℕ,
      ⟪φ r, ι ((P ^ m) u)⟫_ℂ = star (μ r ^ m) * ⟪φ r, ι u⟫_ℂ := by
    intro m u r
    induction m generalizing u with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_apply_eq_comp, ih (P u), hlin_step u r, pow_succ, star_mul']
      ring
  have hι_smul : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → V),
      (fun i ↦ ι ((M • x) i)) = M • (fun i ↦ ι (x i)) := by
    intro M x
    ext i
    simp only [Matrix.Module.smul_apply, map_sum, LinearMap.map_smul]
  let e := complexNatBasisToModuleBasis (n := n) ket
  have hLHS : (fun i ↦ ι (((P ^ n).mapMatrixModule (Fin n) (e k)) i)) =
      (A (k + 1))ᴴ • eMod (k + 1) + B k • eMod k +
        (if 0 < k then A k • eMod (k - 1) else 0) := by
    have htr := congrArg (fun x : Fin n → V ↦ (fun i ↦ ι (x i))) (htrid k)
    rw [htr]
    ext i
    simp only [Pi.add_apply, map_add]
    split_ifs with hk
    · simp [eMod]
    · simp [eMod]
  have heq : matInner (n := n) (fun i ↦ ι (((P ^ n).mapMatrixModule (Fin n) (e k)) i)) (φMod j) =
      matInner (n := n) (eMod k) (φMod j) * αjᴴ := by
    ext r c
    rw [matInner_fun_apply, Matrix.mul_apply, Finset.sum_eq_single c]
    · simp only [LinearMap.mapMatrixModule_apply, LinearMap.compLeft_apply, Function.comp_apply,
        matInner_fun_apply, conjTranspose_apply, αj, Matrix.diagonal_apply, ↓reduceIte, eMod, φMod,
        RCLike.star_def, e]
      rw [hlin_pow n (complexNatBasisToModuleBasis ket k r) (n * j + c.1), mul_comm]
      rfl
    · intro x _ hxc
      simp [αj, hxc.symm]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  rw [hLHS] at heq
  have hif : matInner (n := n) (if 0 < k then A k • eMod (k - 1) else 0) (φMod j) =
      if 0 < k then A k * matInner (n := n) (eMod (k - 1)) (φMod j) else 0 := by
    split_ifs with hk
    · rw [smul_matInner]
    · simp
  simpa only [add_matInner, smul_matInner, hif] using heq

end PowerActionAndAlternant

end Papers.arxiv_2510_25948
