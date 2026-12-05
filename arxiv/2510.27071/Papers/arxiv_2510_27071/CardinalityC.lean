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

public import Papers.arxiv_2510_27071.BlockFDRMC
public import Papers.arxiv_2510_27071.SkeletonConstruction
public import Papers.arxiv_2510_27071.SmallF2Code

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Cardinality of Component $\mathscr{C}$ (Section 3.2.2)

This module formalizes Section 3.2.2 (lines 689–776) of Xu and Li (`arXiv:2510.27071v1`):
1. `dimC n t q m`: exact constructed FDRMC dimension for $\mathcal{F}_m$ ($m \in \text{Fin } 8$)
   across the three regimes ($n \ge 6$; $n = 5, t = 2$ including $q = 2$ and $q > 2$; and
   $n = 5, t \ne 2$).
2. `exists_isFDRMC_residualDiagramC`: existence of an $[\mathcal{F}_m, \mathrm{dimC}\,n\,t\,q\,m,
   2t]_q$ FDRMC over any finite field $F$ for every $m \in \mathrm{classCIndices}\,q\,t$.
3. `cardCFormula` and `ncard_codeC_eq`: exact closed-form formula for $|\mathscr{C}|$ across all
   six parameter regimes (lines 765–775).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_27071

/-! ### 1. Dimension Function `dimC`, Auxiliary Drop/Cast Helpers, and Regime 1 ($n \ge 6$) -/

/-- The constructed dimension exponent `dimC n t q m` of the FDRMC for $\mathcal{F}_m$
($m \in \text{Fin } 8$, corresponding to $\mathcal{F}_1, \dots, \mathcal{F}_8$ in
Section 3.2.2, lines 689–760). -/
@[expose] def dimC (n t q : ℕ) (m : Fin 8) : ℕ :=
  if 6 ≤ n then
    match m with
    | 0 => (t ^ 2 + t) * n - (13 * t ^ 2 / 4 + 5 * t / 2)
    | 1 => (t ^ 2 + t) * n - (13 * t ^ 2 / 4 + 3 * t)
    | 2 => (t ^ 2 + t) * n - (7 * t ^ 2 / 2 + 5 * t / 2)
    | 3 => (t ^ 2 + t) * n - (7 * t ^ 2 / 2 + 5 * t / 2)
    | 4 => (t ^ 2 + t) * n - (7 * t ^ 2 / 2 + 3 * t)
    | 5 => (t ^ 2 + t) * n - (15 * t ^ 2 / 4 + 5 * t / 2)
    | 6 => (t ^ 2 + t) * n - (7 * t ^ 2 / 2 + 3 * t)
    | 7 => (t ^ 2 + t) * n - (15 * t ^ 2 / 4 + 3 * t)
  else if t = 2 then
    if q = 2 then
      match m with | 0 => 12 | 1 => 10 | 2 => 10 | 3 => 10 | 4 => 10 | 5 => 10 | 6 => 10 | 7 => 9
    else
      match m with | 0 => 12 | 1 => 10 | 2 => 10 | 3 => 9 | 4 => 10 | 5 => 10 | 6 => 10 | 7 => 9
  else
    match m with
    | 0 => t ^ 2 + 5 * t / 2
    | 1 => 3 * t ^ 2 / 4 + 5 * t / 2
    | 2 => 3 * t ^ 2 / 4 + 5 * t / 2
    | 3 => t ^ 2 + 5 * t / 2
    | 4 => 3 * t ^ 2 / 4 + 5 * t / 2
    | 5 => 3 * t ^ 2 / 4 + 5 * t / 2
    | 6 => 7 * t / 2
    | 7 => 3 * t

private lemma isFDRMC_iff_C {F : Type*} [Field F] {m n k δ : ℕ}
    {D : RectFerrersDiagram m n} {C : Submodule F (Matrix (Fin m) (Fin n) F)} :
    IsFDRMC F D k δ C ↔
      C ≤ D.matrixSpace F ∧ Module.finrank F C = k ∧ ∀ A ∈ C, A ≠ 0 → δ ≤ A.rank :=
  Iff.rfl

private lemma rank_eq_of_prefix_cols_C {F : Type*} [Field F] {r₁ c₁ c₂ : ℕ}
    (hc : c₂ ≤ c₁) (M₁ : Matrix (Fin r₁) (Fin c₁) F) (M₂ : Matrix (Fin r₁) (Fin c₂) F)
    (hpref : ∀ r (c : Fin c₂), M₁ r ⟨c.val, lt_of_lt_of_le c.isLt hc⟩ = M₂ r c)
    (h0 : ∀ r (c : Fin c₁), c₂ ≤ c.val → M₁ r c = 0) : M₁.rank = M₂.rank := by
  have hrk {r c : ℕ} (M : Matrix (Fin r) (Fin c) F) :
      M.rank = Module.finrank F (LinearMap.range M.vecMulLinear) := by
    rw [← Matrix.rank_transpose]; change Module.finrank F (LinearMap.range Mᵀ.mulVecLin) = _
    rw [Matrix.mulVecLin_transpose]
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker M₁.vecMulLinear
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker M₂.vecMulLinear
  rw [← hrk] at hrn₁ hrn₂
  have hker : LinearMap.ker M₁.vecMulLinear = LinearMap.ker M₂.vecMulLinear := by
    ext u; rw [LinearMap.mem_ker, LinearMap.mem_ker]; change u ᵥ* M₁ = 0 ↔ u ᵥ* M₂ = 0
    refine ⟨fun h ↦ funext fun c ↦ by
      simpa [Matrix.vecMul, dotProduct, hpref] using
        congr_fun h ⟨c.val, lt_of_lt_of_le c.isLt hc⟩,
      fun h ↦ funext fun c ↦ ?_⟩
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    by_cases hlt : c.val < c₂
    · exact (show (∑ r : Fin r₁, u r * M₁ r c) = (u ᵥ* M₂) ⟨c.val, hlt⟩ from
        Finset.sum_congr rfl fun r _ ↦ by
          have := hpref r ⟨c.val, hlt⟩; exact congrArg (u r * ·) this).trans
        (congr_fun h ⟨c.val, hlt⟩)
    · exact Finset.sum_eq_zero fun r _ ↦ by simp [h0 r c (not_lt.mp hlt)]
  rw [hker] at hrn₁; omega

private lemma rank_eq_of_shift_cols_C {F : Type*} [Field F] {r₁ c₁ c₂ : ℕ} (k : ℕ)
    (hk : k + c₂ = c₁) (M₁ : Matrix (Fin r₁) (Fin c₁) F) (M₂ : Matrix (Fin r₁) (Fin c₂) F)
    (h0 : ∀ r (c : Fin c₁), c.val < k → M₁ r c = 0)
    (hshift : ∀ r (c : Fin c₂), M₁ r ⟨k + c.val, by omega⟩ = M₂ r c) : M₁.rank = M₂.rank := by
  have hrk {r c : ℕ} (M : Matrix (Fin r) (Fin c) F) :
      M.rank = Module.finrank F (LinearMap.range M.vecMulLinear) := by
    rw [← Matrix.rank_transpose]; change Module.finrank F (LinearMap.range Mᵀ.mulVecLin) = _
    rw [Matrix.mulVecLin_transpose]
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker M₁.vecMulLinear
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker M₂.vecMulLinear
  rw [← hrk] at hrn₁ hrn₂
  have hker : LinearMap.ker M₁.vecMulLinear = LinearMap.ker M₂.vecMulLinear := by
    ext u; rw [LinearMap.mem_ker, LinearMap.mem_ker]; change u ᵥ* M₁ = 0 ↔ u ᵥ* M₂ = 0
    refine ⟨fun h ↦ funext fun c ↦ by
      simpa [Matrix.vecMul, dotProduct, hshift] using congr_fun h ⟨k + c.val, by omega⟩,
      fun h ↦ funext fun c ↦ ?_⟩
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    by_cases hc : c.val < k
    · exact Finset.sum_eq_zero fun r _ ↦ by simp [h0 r c hc]
    · rw [show (∑ r : Fin r₁, u r * M₁ r c) = (u ᵥ* M₂) ⟨c.val - k, by omega⟩ by
        simp only [Matrix.vecMul, dotProduct, ← hshift]
        exact Finset.sum_congr rfl fun r _ ↦ by congr 2; ext; dsimp; omega, h, Pi.zero_apply]
  rw [hker] at hrn₁; omega

private lemma finrank_map_of_inj_C {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (f : V →ₗ[F] W) (hf : Function.Injective f) (S : Submodule F V) :
    Module.finrank F (S.map f) = Module.finrank F S := by
  let g : S →ₗ[F] S.map f :=
    { toFun := fun x ↦ ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun c x ↦ by ext; simp }
  have hbij : Function.Bijective g :=
    ⟨fun x y h ↦ Subtype.ext (hf (congrArg Subtype.val h)),
     fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  exact (LinearEquiv.ofBijective g hbij).finrank_eq.symm

private lemma dropLeftCols_isFDRMC_C {F : Type*} [Field F] {m n k δ : ℕ}
    (D : RectFerrersDiagram m n) (d : ℕ) (hd : d ≤ n)
    (hC : ∃ C, IsFDRMC F (D.dropLeftCols d) k δ C) :
    ∃ C, IsFDRMC F D k δ C := by
  rcases hC with ⟨C, hC⟩; rw [isFDRMC_iff_C] at hC
  let φ : Matrix (Fin m) (Fin (n - d)) F →ₗ[F] Matrix (Fin m) (Fin n) F :=
    { toFun := fun A i j ↦ if hj : d ≤ j.val then A i ⟨j.val - d, by have := j.isLt; omega⟩ else 0
      map_add' := fun A B ↦ by
        ext i j; change (if hj : d ≤ j.val then (A + B) _ _ else 0) =
          (if hj : d ≤ j.val then A _ _ else 0) + (if hj : d ≤ j.val then B _ _ else 0)
        by_cases hj : d ≤ j.val <;> simp [hj]
      map_smul' := fun c A ↦ by
        ext i j; change (if hj : d ≤ j.val then (c • A) _ _ else 0) =
          c • (if hj : d ≤ j.val then A _ _ else 0)
        by_cases hj : d ≤ j.val <;> simp [hj] }
  have hφ_apply (A : Matrix (Fin m) (Fin (n - d)) F) (i : Fin m) (j : Fin n) :
      φ A i j = if hj : d ≤ j.val then A i ⟨j.val - d, by have := j.isLt; omega⟩ else 0 := rfl
  have hφ_inj : Function.Injective φ := by
    intro A B h; ext i j
    have hv := congr_fun (congr_fun h i) ⟨d + j.val, by have := j.isLt; omega⟩
    rw [hφ_apply, hφ_apply] at hv
    simpa [Nat.le_add_right d j.val] using hv
  have hφ_rank (A : Matrix (Fin m) (Fin (n - d)) F) : (φ A).rank = A.rank := by
    exact rank_eq_of_shift_cols_C d (by omega : d + (n - d) = n) (φ A) A
      (fun i j hj ↦ by rw [hφ_apply]; simp [not_le.mpr hj])
      (fun i j ↦ by rw [hφ_apply]; simp [Nat.le_add_right d j.val])
  refine ⟨C.map φ, ?_⟩; rw [isFDRMC_iff_C]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩ i j hij; rw [hφ_apply]
    split_ifs with hj
    · refine hC.1 hA i ⟨j.val - d, by have := j.isLt; omega⟩ ?_
      rw [RectFerrersDiagram.colHeight_dropLeftCols]
      have hjeq : (⟨d + (j.val - d), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      rwa [hjeq]
    · rfl
  · rw [finrank_map_of_inj_C φ hφ_inj, hC.2.1]
  · rintro _ ⟨A, hA, rfl⟩ hne
    rw [hφ_rank]; exact hC.2.2 A hA fun h0 ↦ hne (by simp [h0])

private lemma dropBottomRows_isFDRMC_C {F : Type*} [Field F] {m m' n k δ : ℕ} (hm : m' ≤ m)
    (D : RectFerrersDiagram m n) (hC : ∃ C, IsFDRMC F (D.clampShift m' n 0) k δ C) :
    ∃ C, IsFDRMC F D k δ C := by
  rcases hC with ⟨C, hC⟩; rw [isFDRMC_iff_C] at hC
  let φ : Matrix (Fin m') (Fin n) F →ₗ[F] Matrix (Fin m) (Fin n) F :=
    { toFun := fun A i j ↦ if hi : i.val < m' then A ⟨i.val, hi⟩ j else 0
      map_add' := fun A B ↦ by
        ext i j; change (if hi : i.val < m' then (A + B) _ _ else 0) =
          (if hi : i.val < m' then A _ _ else 0) + (if hi : i.val < m' then B _ _ else 0)
        by_cases hi : i.val < m' <;> simp [hi]
      map_smul' := fun c A ↦ by
        ext i j; change (if hi : i.val < m' then (c • A) _ _ else 0) =
          c • (if hi : i.val < m' then A _ _ else 0)
        by_cases hi : i.val < m' <;> simp [hi] }
  have hφ_apply (A : Matrix (Fin m') (Fin n) F) (i : Fin m) (j : Fin n) :
      φ A i j = if hi : i.val < m' then A ⟨i.val, hi⟩ j else 0 := rfl
  have hφ_inj : Function.Injective φ := by
    intro A B h; ext i j
    have hv := congr_fun (congr_fun h ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) j
    simpa [hφ_apply, i.isLt] using hv
  have hφ_rank (A : Matrix (Fin m') (Fin n) F) : (φ A).rank = A.rank := by
    rw [← Matrix.rank_transpose (φ A), ← Matrix.rank_transpose A]
    exact rank_eq_of_prefix_cols_C hm (φ A)ᵀ Aᵀ
      (fun j r ↦ by
        change (φ A) ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ j = A r j; simp [hφ_apply, r.isLt])
      (fun _ r hr ↦ by change (φ A) r _ = 0; simp [hφ_apply, not_lt.mpr hr])
  refine ⟨C.map φ, ?_⟩; rw [isFDRMC_iff_C]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩ i j hij; rw [hφ_apply]
    split_ifs with hi
    · refine hC.1 hA ⟨i.val, hi⟩ j ?_
      rw [RectFerrersDiagram.colHeight_clampShift]
      have hj0 : 0 + j.val < n := by simp
      simp only [hj0, ↓reduceDIte]
      have hj_eq : (⟨0 + j.val, hj0⟩ : Fin n) = j := Fin.ext (Nat.zero_add j.val)
      rw [hj_eq]
      exact min_le_of_right_le hij
    · rfl
  · rw [finrank_map_of_inj_C φ hφ_inj, hC.2.1]
  · rintro _ ⟨A, hA, rfl⟩ hne
    rw [hφ_rank]; exact hC.2.2 A hA fun h0 ↦ hne (by simp [h0])

private lemma castDim_isFDRMC_C {F : Type*} [Field F] {m₁ m₂ n₁ n₂ k δ : ℕ}
    {D₁ : RectFerrersDiagram m₁ n₁} {D₂ : RectFerrersDiagram m₂ n₂}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (hD : D₁.castDim hm hn = D₂)
    (hC : ∃ C, IsFDRMC F D₁ k δ C) : ∃ C, IsFDRMC F D₂ k δ C := by
  subst hm; subst hn; subst hD
  rcases hC with ⟨C, hC⟩; rw [isFDRMC_iff_C] at hC
  refine ⟨C, ?_⟩; rw [isFDRMC_iff_C]
  refine ⟨?_, hC.2.1, hC.2.2⟩
  rintro A hA i j hij; exact hC.1 hA i j (by simpa using hij)

private lemma two_le_card_patternResidualHeightC_ge_four : ∀ m : Fin 8,
    2 ≤ (Finset.univ.filter (fun k : Fin 4 ↦ 4 ≤ patternResidualHeightC m k)).card := by decide

private lemma patternResidualHeightC_ge_two : ∀ (m : Fin 8) (k : Fin 4),
    2 ≤ patternResidualHeightC m k := by decide

private lemma patternResidualHeightC_congr {m : Fin 8} {i j : ℕ} {hi : i < 4} {hj : j < 4}
    (h : i = j) : patternResidualHeightC m ⟨i, hi⟩ = patternResidualHeightC m ⟨j, hj⟩ := by
  subst h; rfl

private lemma patternResidualHeightC_def_local :
    patternResidualHeightC = fun m : Fin 8 ↦
      match m with
      | 0 => ![3, 4, 5, 6] | 1 => ![2, 3, 5, 6] | 2 => ![2, 4, 4, 6] | 3 => ![2, 4, 5, 5]
      | 4 => ![3, 3, 5, 5] | 5 => ![3, 4, 4, 5] | 6 => ![3, 3, 4, 6] | 7 => ![2, 3, 4, 5] := rfl

private lemma patternResidualHeightC_sum_offset (a : ℕ) (ha : 1 ≤ a) (m : Fin 8) :
    (∑ k : Fin 4, a * (a * patternResidualHeightC m k - (4 * a - 1))) =
      match m with
      | 0 => 3 * a ^ 2 + 3 * a | 1 => 3 * a ^ 2 + 2 * a | 2 => 2 * a ^ 2 + 3 * a
      | 3 => 2 * a ^ 2 + 3 * a | 4 => 2 * a ^ 2 + 2 * a | 5 => a ^ 2 + 3 * a
      | 6 => 2 * a ^ 2 + 2 * a | 7 => a ^ 2 + 2 * a := by
  have h2 : a * 2 - (4 * a - 1) = 0 := by omega
  have h3 : a * 3 - (4 * a - 1) = 0 := by omega
  have h4 : a * 4 - (4 * a - 1) = 1 := by omega
  have h5 : a * 5 - (4 * a - 1) = a + 1 := by omega
  have h6 : a * 6 - (4 * a - 1) = 2 * a + 1 := by omega
  fin_cases m <;>
    (rw [Fin.sum_univ_four]
     change a * (a * patternResidualHeightC _ 0 - (4 * a - 1)) +
       a * (a * patternResidualHeightC _ 1 - (4 * a - 1)) +
       a * (a * patternResidualHeightC _ 2 - (4 * a - 1)) +
       a * (a * patternResidualHeightC _ 3 - (4 * a - 1)) = _
     rw [patternResidualHeightC_def_local]
     dsimp
     simp only [h2, h3, h4, h5, h6]
     ring)

private lemma fin_div_filter_card {a b : ℕ} (ha : 0 < a) (hb : 4 ≤ b) (p : Fin 4 → Prop)
    [DecidablePred p] :
    (Finset.univ.filter (fun c : Fin (b * a) ↦
        ∃ h : c.val / a < 4, p ⟨c.val / a, h⟩)).card =
      a * (Finset.univ.filter p).card := by
  let e : Fin b × Fin a ≃ Fin (b * a) :=
    { toFun := fun qr ↦ ⟨qr.1.val * a + qr.2.val,
        lt_of_lt_of_le (Nat.add_lt_add_left qr.2.isLt _)
          ((by ring : qr.1.val * a + a = (qr.1.val + 1) * a) ▸
            Nat.mul_le_mul_right a qr.1.isLt)⟩
      invFun := fun c ↦ ⟨⟨c.val / a, (Nat.div_lt_iff_lt_mul ha).mpr c.isLt⟩,
        ⟨c.val % a, Nat.mod_lt _ ha⟩⟩
      left_inv := fun ⟨q, r⟩ ↦ Prod.ext (Fin.ext (by
        dsimp; rw [Nat.add_comm, Nat.add_mul_div_right _ _ ha,
          Nat.div_eq_zero_iff.mpr (Or.inr r.isLt), zero_add]))
        (Fin.ext (by dsimp; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]))
      right_inv := fun c ↦ Fin.ext (Nat.div_add_mod' c.val a) }
  rw [← Fintype.card_coe]
  have hbij : (Finset.univ.filter (fun c : Fin (b * a) ↦ ∃ h : c.val / a < 4, p ⟨c.val / a, h⟩)) =
      (Finset.univ.filter (fun qr : Fin b × Fin a ↦ ∃ h : qr.1.val < 4, p ⟨qr.1.val, h⟩)).map
        e.toEmbedding := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    refine ⟨fun hc ↦ ⟨e.symm c, ?_, e.apply_symm_apply c⟩, fun ⟨⟨q, r⟩, hq, heq⟩ ↦ ?_⟩
    · simpa [e] using hc
    · rw [← heq]; dsimp [e]
      have hdiv : (q.val * a + r.val) / a = q.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ ha,
          Nat.div_eq_zero_iff.mpr (Or.inr r.isLt), zero_add]
      simpa [hdiv] using hq
  rw [hbij, Fintype.card_coe, Finset.card_map]
  have hprod : Finset.univ.filter (fun qr : Fin b × Fin a ↦ ∃ h : qr.1.val < 4, p ⟨qr.1.val, h⟩) =
      (Finset.univ.filter (fun q : Fin b ↦ ∃ h : q.val < 4, p ⟨q.val, h⟩)) ×ˢ
        (Finset.univ : Finset (Fin a)) := by
    ext ⟨q, r⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  congr 1
  refine Finset.card_bij (fun q hq ↦ ⟨q.val, (Finset.mem_filter.mp hq).2.1⟩) ?_ ?_ ?_
  · intro q hq; rcases (Finset.mem_filter.mp hq).2 with ⟨hlt, hp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  · intro a₁ _ a₂ _ h; exact Fin.ext (Fin.mk.inj_iff.mp h)
  · intro k hk; exact ⟨⟨k.val, lt_of_lt_of_le k.isLt hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt, (Finset.mem_filter.mp hk).2⟩, rfl⟩

private lemma card_filter_lt_local_C {a b : ℕ} (h : a ≤ b) :
    (Finset.univ.filter (fun j : Fin b ↦ j.val < a)).card = a := by
  have heq : Finset.univ.filter (fun j : Fin b ↦ j.val < a) = (Finset.univ : Finset (Fin a)).map
      ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt h⟩,
        fun _ _ hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)⟩ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_Ico_local_C {n a b : ℕ} (ha : a ≤ b) (hb : b ≤ n) :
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

private lemma rowWidth_eq_local_C {m n : ℕ} (D : RectFerrersDiagram m n) (i : Fin m) :
    D.rowWidth i = (Finset.univ.filter (fun j : Fin n ↦ i.val < D.colHeight j)).card := rfl

private lemma residualDiagramC_colHeight_local (n t : ℕ) (m : Fin 8) (c : Fin (n * t - 2 * t)) :
    (residualDiagramC n t m).colHeight c =
      if h : 0 < t / 2 ∧ c.val / (t / 2) < 4 then
        (t / 2) * patternResidualHeightC m ⟨c.val / (t / 2), h.2⟩ else 3 * t := rfl

private lemma exists_isFDRMC_residualDiagramC_ge6 (F : Type*) [Field F] [Finite F]
    {n t : ℕ} (hn : 6 ≤ n) (ht : Even t) (ht2 : 2 ≤ t) (m : Fin 8) :
    ∃ C : Submodule F (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F),
      IsFDRMC F (residualDiagramC n t m) (dimC n t 0 m) (2 * t) C := by
  obtain ⟨a, rfl⟩ := ht
  have ha : 1 ≤ a := by omega
  have hta : (a + a) / 2 = a := by omega
  have hcols_eq : n * (a + a) - 2 * (a + a) = (2 * n - 4) * a := by
    calc n * (a + a) - 2 * (a + a)
        = (n - 2) * (a + a) := by rw [← Nat.sub_mul n 2 (a + a)]
      _ = (n - 2) * (2 * a) := by rw [two_mul]
      _ = (2 * (n - 2)) * a := by ring
      _ = (2 * n - 4) * a := by rw [Nat.mul_sub_left_distrib]
  have hnt : 3 * (a + a) ≤ n * (a + a) - 2 * (a + a) := by
    rw [hcols_eq]
    have h4 : 6 ≤ 2 * n - 4 := by omega
    calc 3 * (a + a) = 6 * a := by ring
      _ ≤ (2 * n - 4) * a := Nat.mul_le_mul_right a h4
  have hcolD_eq : ∀ c : Fin (n * (a + a) - 2 * (a + a)),
      (residualDiagramC n (a + a) m).colHeight c =
        if h : c.val / a < 4 then a * patternResidualHeightC m ⟨c.val / a, h⟩
        else 3 * (a + a) := fun c ↦ by
    rw [residualDiagramC_colHeight_local]
    have hpos : 0 < (a + a) / 2 := by omega
    by_cases h4 : c.val / a < 4
    · have hc_div : c.val / ((a + a) / 2) < 4 := by rw [hta]; exact h4
      have h' : 0 < (a + a) / 2 ∧ c.val / ((a + a) / 2) < 4 := ⟨hpos, hc_div⟩
      rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h4),
        patternResidualHeightC_congr (m := m) (hi := hc_div) (hj := h4) (by rw [hta]), hta]
    · have h' : ¬ (0 < (a + a) / 2 ∧ c.val / ((a + a) / 2) < 4) := by
        rw [hta]; exact fun hc ↦ h4 hc.2
      rw [dite_eq_right_of_eq_false (eq_false h'), dite_eq_right_of_eq_false (eq_false h4)]
  let D := residualDiagramC n (a + a) m
  have hcol_T : ∀ r : Fin (3 * (a + a)), 3 * (a + a) - (2 * (a + a) - 1) ≤ r.val →
      3 * (a + a) ≤ D.transpose.colHeight r := by
    intro r hr
    rw [RectFerrersDiagram.colHeight_transpose, rowWidth_eq_local_C]
    have hrev : r.rev.val < 4 * a - 1 := by rw [Fin.val_rev]; omega
    let S₁ := Finset.univ.filter (fun c : Fin (n * (a + a) - 2 * (a + a)) ↦
      ∃ h : c.val / a < 4, 4 ≤ patternResidualHeightC m ⟨c.val / a, h⟩)
    let S₂ := Finset.univ.filter (fun c : Fin (n * (a + a) - 2 * (a + a)) ↦ 4 ≤ c.val / a)
    have hsub : S₁ ∪ S₂ ⊆ Finset.univ.filter (fun c ↦ r.rev.val < D.colHeight c) := by
      intro c hc; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      change r.rev.val < (residualDiagramC n (a + a) m).colHeight c
      rw [hcolD_eq c]
      rcases Finset.mem_union.mp hc with hc1 | hc2
      · rcases (Finset.mem_filter.mp hc1).2 with ⟨h4, hge4⟩
        rw [dite_eq_left_of_eq_true (eq_true h4)]
        have : 4 * a ≤ a * patternResidualHeightC m ⟨c.val / a, h4⟩ := by
          rw [mul_comm 4 a]; exact Nat.mul_le_mul_left a hge4
        omega
      · have hc4 := (Finset.mem_filter.mp hc2).2
        have hnot : ¬ c.val / a < 4 := Nat.not_lt.mpr hc4
        rw [dite_eq_right_of_eq_false (eq_false hnot)]; omega
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun c h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
    have hcard₁ : S₁.card = a * (Finset.univ.filter (fun k : Fin 4 ↦
        4 ≤ patternResidualHeightC m k)).card := by
      let S₁' := Finset.univ.filter (fun c : Fin ((2 * n - 4) * a) ↦
        ∃ h : c.val / a < 4, 4 ≤ patternResidualHeightC m ⟨c.val / a, h⟩)
      have hbij : S₁.card = S₁'.card := Finset.card_bij (fun c _ ↦ Fin.cast hcols_eq c)
        (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h))
        (fun c hc ↦ ⟨Fin.cast hcols_eq.symm c,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩, rfl⟩)
      have h2n4 : 4 ≤ 2 * n - 4 := by omega
      exact hbij.trans
        (fin_div_filter_card ha h2n4 (fun k : Fin 4 ↦ 4 ≤ patternResidualHeightC m k))
    have hcard₂ : S₂.card = (2 * n - 8) * a := by
      have hge : ∀ c : Fin (n * (a + a) - 2 * (a + a)), 4 ≤ c.val / a ↔ 4 * a ≤ c.val :=
        fun c ↦ Nat.le_div_iff_mul_le ha
      have hflt : S₂ = Finset.univ.filter (fun c : Fin (n * (a + a) - 2 * (a + a)) ↦
          4 * a ≤ c.val) := by ext c; simp [S₂, hge]
      rw [hflt]
      have hcompl := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun c : Fin (n * (a + a) - 2 * (a + a)) ↦ 4 * a ≤ c.val)
      have hlt_eq : (Finset.univ.filter (fun c : Fin (n * (a + a) - 2 * (a + a)) ↦
          ¬ 4 * a ≤ c.val)) =
          Finset.univ.filter (fun c : Fin (n * (a + a) - 2 * (a + a)) ↦ c.val < 4 * a) := by
        ext c; simp
      have h4a_le : 4 * a ≤ n * (a + a) - 2 * (a + a) := by
        rw [hcols_eq]; exact Nat.mul_le_mul_right a (by omega)
      rw [hlt_eq, card_filter_lt_local_C h4a_le, Finset.card_univ, Fintype.card_fin] at hcompl
      have hsub_4a : n * (a + a) - 2 * (a + a) - 4 * a = (2 * n - 8) * a := by
        rw [hcols_eq, ← Nat.sub_mul, show 2 * n - 4 - 4 = 2 * n - 8 by omega]
      omega
    have hm2 := two_le_card_patternResidualHeightC_ge_four m
    have hle_sum : 3 * (a + a) ≤ S₁.card + S₂.card := by
      have h2a : a * 2 ≤ S₁.card := by rw [hcard₁]; exact Nat.mul_le_mul_left a hm2
      rw [hcard₂]
      have hle_2n : 4 ≤ 2 * n - 8 := by omega
      have h6a : 6 * a ≤ a * 2 + (2 * n - 8) * a := by
        calc 6 * a = 2 * a + 4 * a := by ring
          _ ≤ a * 2 + (2 * n - 8) * a := by
            rw [mul_comm a 2]; exact Nat.add_le_add_left (Nat.mul_le_mul_right a hle_2n) _
      omega
    exact hle_sum.trans ((Finset.card_union_of_disjoint hdisj).symm ▸ Finset.card_le_card hsub)
  obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F D.transpose hnt
    (by omega : 1 ≤ 2 * (a + a)) (by omega : 2 * (a + a) ≤ 3 * (a + a)) hcol_T
  have hdim_eq : (∑ r ∈ Finset.univ.filter (fun r : Fin (3 * (a + a)) ↦
      r.val < 3 * (a + a) - (2 * (a + a) - 1)), D.transpose.colHeight r) = dimC n (a + a) 0 m := by
    have hnu : (∑ r ∈ Finset.univ.filter (fun r : Fin (3 * (a + a)) ↦
        r.val < 3 * (a + a) - (2 * (a + a) - 1)), D.transpose.colHeight r) =
        ∑ c : Fin (n * (a + a) - 2 * (a + a)), (D.colHeight c - (2 * (a + a) - 1)) := by
      have h0 : (∑ r ∈ Finset.univ.filter (fun r : Fin (3 * (a + a)) ↦
          r.val < 3 * (a + a) - (2 * (a + a) - 1)), D.transpose.colHeight r) =
          D.transpose.nuAt (2 * (a + a)) 0 := (D.transpose.nuAt_zero (2 * (a + a))).symm
      rw [h0, D.nuAt_transpose (by omega : 0 < 2 * (a + a)),
        show 2 * (a + a) - 1 - 0 = 2 * (a + a) - 1 by omega, D.nuAt_def,
        show 2 * (a + a) - 1 - (2 * (a + a) - 1) = 0 by omega,
        show n * (a + a) - 2 * (a + a) - 0 = n * (a + a) - 2 * (a + a) by omega]
      have hall : Finset.univ.filter (fun c : Fin (n * (a + a) - 2 * (a + a)) ↦
          c.val < n * (a + a) - 2 * (a + a)) = Finset.univ := by ext c; simp
      rw [hall]
    rw [hnu, show 2 * (a + a) - 1 = 4 * a - 1 by omega]
    let eC := Fin.castOrderIso hcols_eq
    have heq_sum : ∑ c : Fin (n * (a + a) - 2 * (a + a)), (D.colHeight c - (4 * a - 1)) =
        ∑ c : Fin ((2 * n - 4) * a), (D.colHeight (Fin.cast hcols_eq.symm c) - (4 * a - 1)) :=
      (Equiv.sum_comp eC.toEquiv.symm fun c ↦ D.colHeight c - (4 * a - 1)).symm
    rw [heq_sum]
    let S₁ : Finset (Fin ((2 * n - 4) * a)) :=
      Finset.univ.filter (fun c ↦ c.val < 4 * a)
    let S₂ : Finset (Fin ((2 * n - 4) * a)) :=
      Finset.univ.filter (fun c ↦ 4 * a ≤ c.val)
    have hunion : (Finset.univ : Finset (Fin ((2 * n - 4) * a))) = S₁ ∪ S₂ := by
      ext c; simp only [S₁, S₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      exact lt_or_ge c.val (4 * a)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun c h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj]
    let eB : Fin (2 * n - 4) × Fin a ≃ Fin ((2 * n - 4) * a) :=
      { toFun := fun qr ↦ ⟨qr.1.val * a + qr.2.val,
          lt_of_lt_of_le (Nat.add_lt_add_left qr.2.isLt _)
            ((by ring : qr.1.val * a + a = (qr.1.val + 1) * a) ▸
              Nat.mul_le_mul_right a qr.1.isLt)⟩
        invFun := fun c ↦ ⟨⟨c.val / a, (Nat.div_lt_iff_lt_mul ha).mpr c.isLt⟩,
          ⟨c.val % a, Nat.mod_lt _ ha⟩⟩
        left_inv := fun ⟨q, r⟩ ↦ Prod.ext (Fin.ext (by
          dsimp; rw [Nat.add_comm, Nat.add_mul_div_right _ _ ha,
            Nat.div_eq_zero_iff.mpr (Or.inr r.isLt), zero_add]))
          (Fin.ext (by
            dsimp; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]))
        right_inv := fun c ↦ Fin.ext (Nat.div_add_mod' c.val a) }
    have hleft : ∑ c ∈ S₁, (D.colHeight (Fin.cast hcols_eq.symm c) - (4 * a - 1)) =
        ∑ k : Fin 4, a * (a * patternResidualHeightC m k - (4 * a - 1)) := by
      have hbij : ∑ c ∈ S₁, (D.colHeight (Fin.cast hcols_eq.symm c) - (4 * a - 1)) =
          ∑ qr ∈ (Finset.univ : Finset (Fin 4 × Fin a)),
            (D.colHeight (Fin.cast hcols_eq.symm (eB (⟨qr.1.val, by omega⟩, qr.2))) -
              (4 * a - 1)) := by
        refine (Finset.sum_bij (fun (qr : Fin 4 × Fin a) _ ↦ eB (⟨qr.1.val, by omega⟩, qr.2))
          (fun qr _ ↦ ?_) (fun qr₁ _ qr₂ _ heq ↦ ?_) (fun c hc ↦ ?_)
          (fun _ _ ↦ rfl)).symm
        · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, eB]
          calc qr.1.val * a + qr.2.val < qr.1.val * a + a := Nat.add_lt_add_left qr.2.isLt _
            _ = (qr.1.val + 1) * a := by ring
            _ ≤ 4 * a := Nat.mul_le_mul_right a qr.1.isLt
        · have hinj := eB.injective heq
          have h1 : qr₁.1 = qr₂.1 := Fin.ext (by simpa using congrArg (fun p ↦ p.1.val) hinj)
          have h2 : qr₁.2 = qr₂.2 := by simpa using congrArg Prod.snd hinj
          exact Prod.ext h1 h2
        · have hc_lt : c.val < 4 * a := (Finset.mem_filter.mp hc).2
          have hdiv4 : c.val / a < 4 := (Nat.div_lt_iff_lt_mul ha).mpr hc_lt
          refine ⟨(⟨c.val / a, hdiv4⟩, ⟨c.val % a, Nat.mod_lt _ ha⟩), Finset.mem_univ _, ?_⟩
          exact Fin.ext (by dsimp [eB]; exact Nat.div_add_mod' c.val a)
      rw [hbij, show (Finset.univ : Finset (Fin 4 × Fin a)) = Finset.univ ×ˢ Finset.univ from rfl,
        Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hconst (r : Fin a) :
          D.colHeight (Fin.cast hcols_eq.symm (eB (⟨k.val, by omega⟩, r))) - (4 * a - 1) =
            a * patternResidualHeightC m k - (4 * a - 1) := by
        change (residualDiagramC n (a + a) m).colHeight _ - _ = _
        rw [hcolD_eq]
        have hdiv_eq : (Fin.cast hcols_eq.symm (eB (⟨k.val, by omega⟩, r))).val / a = k.val := by
          dsimp [eB]
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ ha,
            Nat.div_eq_zero_iff.mpr (Or.inr r.isLt), zero_add]
        have h4 : (Fin.cast hcols_eq.symm (eB (⟨k.val, by omega⟩, r))).val / a < 4 := by
          rw [hdiv_eq]; exact k.isLt
        rw [dite_eq_left_of_eq_true (eq_true h4),
          patternResidualHeightC_congr (m := m) (hi := h4) (hj := k.isLt) hdiv_eq]
      rw [Finset.sum_congr rfl fun r _ ↦ hconst r, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have hright : ∑ c ∈ S₂, (D.colHeight (Fin.cast hcols_eq.symm c) - (4 * a - 1)) =
        (2 * n - 8) * a * (2 * a + 1) := by
      have hconst (c : Fin ((2 * n - 4) * a)) (hc : c ∈ S₂) :
          D.colHeight (Fin.cast hcols_eq.symm c) - (4 * a - 1) = 2 * a + 1 := by
        have hc4 : 4 * a ≤ c.val := (Finset.mem_filter.mp hc).2
        change (residualDiagramC n (a + a) m).colHeight _ - _ = _
        rw [hcolD_eq]
        have hnot : ¬ (Fin.cast hcols_eq.symm c).val / a < 4 := by
          dsimp; exact Nat.not_lt.mpr ((Nat.le_div_iff_mul_le ha).mpr hc4)
        rw [dite_eq_right_of_eq_false (eq_false hnot)]; omega
      have hcardS₂ : S₂.card = (2 * n - 8) * a := by
        have hcompl := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun c : Fin ((2 * n - 4) * a) ↦ 4 * a ≤ c.val)
        have hlt_eq :
            Finset.univ.filter (fun c : Fin ((2 * n - 4) * a) ↦ ¬ 4 * a ≤ c.val) = S₁ := by
          ext c; simp [S₁]
        have h4a_le : 4 * a ≤ (2 * n - 4) * a := Nat.mul_le_mul_right a (by omega)
        rw [hlt_eq, show S₁.card = 4 * a from card_filter_lt_local_C h4a_le,
          Finset.card_univ, Fintype.card_fin] at hcompl
        have hsub : (2 * n - 4) * a - 4 * a = (2 * n - 8) * a := by
          rw [← Nat.sub_mul, show 2 * n - 4 - 4 = 2 * n - 8 by omega]
        have hcompl' : S₂.card + 4 * a = (2 * n - 4) * a := hcompl
        omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcardS₂, smul_eq_mul]
    rw [hleft, hright, patternResidualHeightC_sum_offset a ha m]
    have h4a_pow : (a + a) ^ 2 = 4 * a ^ 2 := by ring
    have hdiv_t2 : ∀ c : ℕ, c * (a + a) ^ 2 / 4 = c * a ^ 2 := fun c ↦ by
      rw [h4a_pow, show c * (4 * a ^ 2) = (c * a ^ 2) * 4 by ring, Nat.mul_div_cancel _ (by omega)]
    have hdiv_2t2 : ∀ c : ℕ, c * (a + a) ^ 2 / 2 = 2 * c * a ^ 2 := fun c ↦ by
      rw [h4a_pow, show c * (4 * a ^ 2) = (2 * c * a ^ 2) * 2 by ring,
        Nat.mul_div_cancel _ (by omega)]
    have hdiv_t : ∀ c : ℕ, c * (a + a) / 2 = c * a := fun c ↦ by
      rw [show c * (a + a) = (c * a) * 2 by ring, Nat.mul_div_cancel _ (by omega)]
    have hbase : ((a + a) ^ 2 + (a + a)) * n = (2 * n - 8) * a * (2 * a + 1) +
        (16 * a ^ 2 + 8 * a) := by
      have h2n : (2 * n - 8) + 8 = 2 * n := by omega
      calc ((a + a) ^ 2 + (a + a)) * n
          = (2 * n) * a * (2 * a + 1) := by ring
        _ = ((2 * n - 8) + 8) * a * (2 * a + 1) := by rw [h2n]
        _ = (2 * n - 8) * a * (2 * a + 1) + 8 * a * (2 * a + 1) := by ring
        _ = (2 * n - 8) * a * (2 * a + 1) + (16 * a ^ 2 + 8 * a) := by ring
    have hsub_id (c₁ c₂ d₁ d₂ : ℕ) (hc : c₁ + c₂ = 16) (hd : d₁ + d₂ = 8) :
        (c₁ * a ^ 2 + d₁ * a) + (2 * n - 8) * a * (2 * a + 1) =
          ((a + a) ^ 2 + (a + a)) * n - (c₂ * a ^ 2 + d₂ * a) := by
      rw [hbase]
      have hsum_eq : (16 * a ^ 2 + 8 * a) = (c₁ * a ^ 2 + d₁ * a) + (c₂ * a ^ 2 + d₂ * a) := by
        calc 16 * a ^ 2 + 8 * a = (c₁ + c₂) * a ^ 2 + (d₁ + d₂) * a := by rw [hc, hd]
          _ = (c₁ * a ^ 2 + d₁ * a) + (c₂ * a ^ 2 + d₂ * a) := by ring
      omega
    dsimp [dimC]; simp only [hn, ↓reduceIte]
    fin_cases m <;> dsimp <;> simp only [hdiv_t2, hdiv_2t2, hdiv_t]
    · exact hsub_id 3 13 3 5 rfl rfl
    · rw [show 3 * (a + a) = 6 * a by ring]; exact hsub_id 3 13 2 6 rfl rfl
    · exact hsub_id 2 14 3 5 rfl rfl
    · exact hsub_id 2 14 3 5 rfl rfl
    · rw [show 2 * 7 * a ^ 2 + 3 * (a + a) = 14 * a ^ 2 + 6 * a by ring]
      exact hsub_id 2 14 2 6 rfl rfl
    · simpa [one_mul] using hsub_id 1 15 3 5 rfl rfl
    · rw [show 2 * 7 * a ^ 2 + 3 * (a + a) = 14 * a ^ 2 + 6 * a by ring]
      exact hsub_id 2 14 2 6 rfl rfl
    · rw [show 3 * (a + a) = 6 * a by ring]
      convert hsub_id 1 15 2 6 rfl rfl using 1; ring
  rw [hdim_eq] at hC
  exact (exists_isFDRMC_transpose_iff D _ _).mp ⟨C, hC⟩

/-! ### 2. Regime 2 ($n = 5, t = 2$) and Regime 3 ($n = 5, t \ge 4$ even) -/

private lemma exists_isFDRMC_residualDiagramC_eq5_t2 (F : Type*) [Field F] [Finite F] (m : Fin 8) :
    let _ : Fintype F := Fintype.ofFinite F
    ∃ C : Submodule F (Matrix (Fin 6) (Fin (5 * 2 - 2 * 2)) F),
      IsFDRMC F (residualDiagramC 5 2 m) (dimC 5 2 (Fintype.card F) m) 4 C := by
  dsimp only
  let D := residualDiagramC 5 2 m
  have hdim_eq : dimC 5 2 (@Fintype.card F (Fintype.ofFinite F)) m =
      if @Fintype.card F (Fintype.ofFinite F) = 2 then
        match m with
        | 0 => 12 | 1 => 10 | 2 => 10 | 3 => 10 | 4 => 10 | 5 => 10 | 6 => 10 | 7 => 9
      else
        match m with
        | 0 => 12 | 1 => 10 | 2 => 10 | 3 => 9 | 4 => 10 | 5 => 10 | 6 => 10 | 7 => 9 := rfl
  rw [hdim_eq]
  fin_cases m
  · dsimp
    have hm0 : (if @Fintype.card F (Fintype.ofFinite F) = 2 then 12 else 12) = 12 := by
      split_ifs <;> rfl
    rw [hm0]
    obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F D le_rfl (by omega)
      (by omega : 4 ≤ 6) (fun c hc ↦ by fin_cases c <;> revert hc <;> decide)
    have hsum : (∑ c ∈ Finset.univ.filter (fun c : Fin 6 ↦ c.val < 6 - (4 - 1)),
        D.colHeight c) = 12 := by decide
    exact ⟨C, by rwa [hsum] at hC⟩
  · dsimp
    have hm1 : (if @Fintype.card F (Fintype.ofFinite F) = 2 then 10 else 10) = 10 := by
      split_ifs <;> rfl
    rw [hm1]
    obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F D le_rfl (by omega)
      (by omega : 4 ≤ 6) (fun c hc ↦ by fin_cases c <;> revert hc <;> decide)
    have hsum : (∑ c ∈ Finset.univ.filter (fun c : Fin 6 ↦ c.val < 6 - (4 - 1)),
        D.colHeight c) = 10 := by decide
    exact ⟨C, by rwa [hsum] at hC⟩
  · dsimp
    have hm2 : (if @Fintype.card F (Fintype.ofFinite F) = 2 then 10 else 10) = 10 := by
      split_ifs <;> rfl
    rw [hm2]
    obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F D le_rfl (by omega)
      (by omega : 4 ≤ 6) (fun c hc ↦ by fin_cases c <;> revert hc <;> decide)
    have hsum : (∑ c ∈ Finset.univ.filter (fun c : Fin 6 ↦ c.val < 6 - (4 - 1)),
        D.colHeight c) = 10 := by decide
    exact ⟨C, by rwa [hsum] at hC⟩
  · dsimp
    by_cases hq2 : @Fintype.card F (Fintype.ofFinite F) = 2
    · simp only [hq2, ↓reduceIte]
      have hD6 : D = diag245566 := by
        refine RectFerrersDiagram.ext (funext fun c ↦ ?_); fin_cases c <;> decide
      obtain ⟨C, hC⟩ := exists_isFDRMC_245566_ten F hq2
      rw [← hD6] at hC; exact ⟨C, hC⟩
    · simp only [hq2, ↓reduceIte]
      refine dropLeftCols_isFDRMC_C D 1 (by decide) ?_
      refine dropBottomRows_isFDRMC_C (m' := 5) (by decide) (D.dropLeftCols 1) ?_
      let D5 := ((D.dropLeftCols 1).clampShift 5 (6 - 1) 0)
      have hcol : ∀ c : Fin 5, 5 - (4 - 1) ≤ c.val → 5 ≤ D5.colHeight c := by
        intro c hc; fin_cases c <;> revert hc <;> decide
      obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F D5 le_rfl (by omega)
        (by omega : 4 ≤ 5) hcol
      have hsum : (∑ c ∈ Finset.univ.filter (fun c : Fin 5 ↦ c.val < 5 - (4 - 1)),
          D5.colHeight c) = 9 := by decide
      exact ⟨C, by rwa [hsum] at hC⟩
  · dsimp
    have hm4 : (if @Fintype.card F (Fintype.ofFinite F) = 2 then 10 else 10) = 10 := by
      split_ifs <;> rfl
    rw [hm4]
    obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F D.transpose le_rfl (by omega)
      (by omega : 4 ≤ 6) (fun c hc ↦ by fin_cases c <;> revert hc <;> decide)
    have hsum : (∑ c ∈ Finset.univ.filter (fun c : Fin 6 ↦ c.val < 6 - (4 - 1)),
        D.transpose.colHeight c) = 10 := by decide
    exact (exists_isFDRMC_transpose_iff D 10 4).mp ⟨C, by rwa [hsum] at hC⟩
  · dsimp
    have hm5 : (if @Fintype.card F (Fintype.ofFinite F) = 2 then 10 else 10) = 10 := by
      split_ifs <;> rfl
    rw [hm5]
    obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F D.transpose le_rfl (by omega)
      (by omega : 4 ≤ 6) (fun c hc ↦ by fin_cases c <;> revert hc <;> decide)
    have hsum : (∑ c ∈ Finset.univ.filter (fun c : Fin 6 ↦ c.val < 6 - (4 - 1)),
        D.transpose.colHeight c) = 10 := by decide
    exact (exists_isFDRMC_transpose_iff D 10 4).mp ⟨C, by rwa [hsum] at hC⟩
  · dsimp
    have hm6 : (if @Fintype.card F (Fintype.ofFinite F) = 2 then 10 else 10) = 10 := by
      split_ifs <;> rfl
    rw [hm6]
    obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F D le_rfl (by omega)
      (by omega : 4 ≤ 6) (fun c hc ↦ by fin_cases c <;> revert hc <;> decide)
    have hsum : (∑ c ∈ Finset.univ.filter (fun c : Fin 6 ↦ c.val < 6 - (4 - 1)),
        D.colHeight c) = 10 := by decide
    exact ⟨C, by rwa [hsum] at hC⟩
  · dsimp
    have hm7 : (if @Fintype.card F (Fintype.ofFinite F) = 2 then 9 else 9) = 9 := by
      split_ifs <;> rfl
    rw [hm7]
    obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_missing_dots_le F D le_rfl (by omega)
      (by omega : 4 ≤ 6) (fun i hi ↦ by fin_cases i <;> revert hi <;> decide)
    have hsum : (∑ c ∈ Finset.univ.filter (fun c : Fin 6 ↦ c.val < 6 - (4 - 1)),
        D.colHeight c) = 9 := by decide
    exact ⟨C, by rwa [hsum] at hC⟩

private lemma residualDiagramC_eq5_colHeight {a : ℕ} (ha : 2 ≤ a) (m : Fin 8)
    (c : Fin (5 * (a + a) - 2 * (a + a))) :
    (residualDiagramC 5 (a + a) m).colHeight c =
      if h : c.val / a < 4 then a * patternResidualHeightC m ⟨c.val / a, h⟩ else 6 * a := by
  have hta : (a + a) / 2 = a := by omega
  have hpos : 0 < (a + a) / 2 := by omega
  rw [residualDiagramC_colHeight_local]
  by_cases h : c.val / a < 4
  · have hc_div : c.val / ((a + a) / 2) < 4 := by rw [hta]; exact h
    have h' : 0 < (a + a) / 2 ∧ c.val / ((a + a) / 2) < 4 := ⟨hpos, hc_div⟩
    rw [dite_eq_left_of_eq_true (eq_true h'), dite_eq_left_of_eq_true (eq_true h),
      patternResidualHeightC_congr (m := m) (hi := hc_div) (hj := h) (by rw [hta]), hta]
  · have h' : ¬ (0 < (a + a) / 2 ∧ c.val / ((a + a) / 2) < 4) := by
      rw [hta]; exact fun hc ↦ h hc.2
    rw [dite_eq_right_of_eq_false (eq_false h'), dite_eq_right_of_eq_false (eq_false h)]
    omega

private lemma exists_isFDRMC_residualDiagramC_eq5_ge4_upperTri (F : Type*) [Field F] [Finite F]
    {a rA : ℕ} (ha : 2 ≤ a) (m : Fin 8) (hr1 : 2 ≤ rA) (hr2 : rA ≤ 4)
    (hpref : ∀ k : Fin 4, k.val < 2 → rA ≤ patternResidualHeightC m k)
    (hsuf : ∀ k : Fin 4, 2 ≤ k.val → 4 ≤ patternResidualHeightC m k)
    (hbr_full : ∀ k : Fin 4, 6 - rA ≤ k.val → 6 ≤ patternResidualHeightC m k) :
    ∃ C : Submodule F (Matrix (Fin (3 * (a + a))) (Fin (5 * (a + a) - 2 * (a + a))) F),
      IsFDRMC F (residualDiagramC 5 (a + a) m) (rA * a + 4 * a) (2 * (a + a)) C := by
  let D := residualDiagramC 5 (a + a) m
  have hrows : 4 * a + 2 * a = 3 * (a + a) := by omega
  have hcols : 2 * a + 4 * a = 5 * (a + a) - 2 * (a + a) := by omega
  let D' := D.castDim hrows.symm hcols.symm
  refine castDim_isFDRMC_C hrows hcols (D₁ := D') (by ext c; simp [D', D]) ?_
  have hrA2 : 2 * a ≤ rA * a := Nat.mul_le_mul_right a hr1
  obtain ⟨C₁, hC₁⟩ := exists_isLinearMRDCode F (rA * a) (2 * a) (2 * a)
    (by omega) (le_min hrA2 le_rfl)
  obtain ⟨C₂, hC₂⟩ := exists_isLinearMRDCode F (4 * a) (4 * a) (4 * a)
    (by omega) (le_min le_rfl le_rfl)
  rw [isLinearMRDCode_iff, mrdBound_of_ge hrA2 (by omega : 1 ≤ 2 * a),
    show 2 * a + 1 - 2 * a = 1 by omega, mul_one] at hC₁
  rw [isLinearMRDCode_iff, mrdBound_of_le le_rfl (by omega : 1 ≤ 4 * a),
    show 4 * a + 1 - 4 * a = 1 by omega, mul_one] at hC₂
  let pad : Matrix (Fin (rA * a)) (Fin (2 * a)) F →ₗ[F] Matrix (Fin (4 * a)) (Fin (2 * a)) F :=
    { toFun := fun A i j ↦ if hi : i.val < rA * a then A ⟨i.val, hi⟩ j else 0
      map_add' := fun A B ↦ by
        ext i j; change (if hi : i.val < rA * a then (A + B) _ _ else 0) =
          (if hi : i.val < rA * a then A _ _ else 0) +
            (if hi : i.val < rA * a then B _ _ else 0)
        by_cases hi : i.val < rA * a <;> simp [hi]
      map_smul' := fun c A ↦ by
        ext i j; change (if hi : i.val < rA * a then (c • A) _ _ else 0) =
          c • (if hi : i.val < rA * a then A _ _ else 0)
        by_cases hi : i.val < rA * a <;> simp [hi] }
  have hpad_apply (A : Matrix (Fin (rA * a)) (Fin (2 * a)) F) (i : Fin (4 * a))
      (j : Fin (2 * a)) :
      pad A i j = if hi : i.val < rA * a then A ⟨i.val, hi⟩ j else 0 := rfl
  have hrA4 : rA * a ≤ 4 * a := Nat.mul_le_mul_right a hr2
  have hpad_inj : Function.Injective pad := fun A B h ↦ Matrix.ext fun i j ↦ by
    have hv := congr_fun (congr_fun h ⟨i.val, lt_of_lt_of_le i.isLt hrA4⟩) j
    rw [hpad_apply, hpad_apply, dite_eq_left_of_eq_true (eq_true i.isLt),
      dite_eq_left_of_eq_true (eq_true i.isLt)] at hv
    exact hv
  have hpad_rk (A : Matrix (Fin (rA * a)) (Fin (2 * a)) F) : (pad A).rank = A.rank := by
    rw [← Matrix.rank_transpose (pad A), ← Matrix.rank_transpose A]
    refine rank_eq_of_prefix_cols_C hrA4 (pad A)ᵀ Aᵀ
      (fun j r ↦ by
        change pad A ⟨r.val, lt_of_lt_of_le r.isLt hrA4⟩ j = A r j
        rw [hpad_apply, dite_eq_left_of_eq_true (eq_true r.isLt)])
      (fun j r hr ↦ by
        change pad A r j = 0
        rw [hpad_apply, dite_eq_right_of_eq_false (eq_false (Nat.not_lt.mpr hr))])
  let C₁' := C₁.map pad
  have hC₁' : IsLinearRankMetricCode F (rA * a) (2 * a) C₁' :=
    ⟨by rw [finrank_map_of_inj_C pad hpad_inj, hC₁.1], fun _ ⟨A, hA, hAeq⟩ hne ↦ by
      subst hAeq; rw [hpad_rk]; exact hC₁.2 A hA fun h0 ↦ hne (by simp [h0])⟩
  let off : ℕ := (4 - rA) * a
  have hoff_add : off + rA * a = 4 * a := by
    dsimp [off]; rw [← Nat.add_mul, Nat.sub_add_cancel hr2]
  let ψ : Matrix (Fin (4 * a)) (Fin (2 * a)) F →ₗ[F] Matrix (Fin (2 * a)) (Fin (4 * a)) F :=
    { toFun := fun A i j ↦
        if hj : off ≤ j.val then A ⟨j.val - off, by have := j.isLt; omega⟩ i else 0
      map_add' := fun A B ↦ by
        ext i j; change (if hj : off ≤ j.val then (A + B) _ _ else 0) =
          (if hj : off ≤ j.val then A _ _ else 0) + (if hj : off ≤ j.val then B _ _ else 0)
        by_cases hj : off ≤ j.val <;> simp [hj]
      map_smul' := fun c A ↦ by
        ext i j; change (if hj : off ≤ j.val then (c • A) _ _ else 0) =
          c • (if hj : off ≤ j.val then A _ _ else 0)
        by_cases hj : off ≤ j.val <;> simp [hj] }
  have hψ_apply (A : Matrix (Fin (4 * a)) (Fin (2 * a)) F) (i : Fin (2 * a)) (j : Fin (4 * a)) :
      ψ A i j = if hj : off ≤ j.val then A ⟨j.val - off, by have := j.isLt; omega⟩ i else 0 := rfl
  have hψ_rk : ∀ A ∈ C₁', A ≠ 0 → 2 * a ≤ (ψ A).rank := fun _ ⟨B, hB, hBeq⟩ hne ↦ by
    subst hBeq
    have hB_ne : B ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hrk : (ψ (pad B)).rank = B.rank := by
      refine (rank_eq_of_shift_cols_C off hoff_add (ψ (pad B)) Bᵀ
        (fun i j hj ↦ by
          rw [hψ_apply, dite_eq_right_of_eq_false (eq_false (Nat.not_le.mpr hj))])
        (fun i j ↦ by
          rw [hψ_apply, dite_eq_left_of_eq_true (eq_true (Nat.le_add_right off j.val)),
            hpad_apply, dite_eq_left_of_eq_true (eq_true (by omega : off + j.val - off < rA * a))]
          exact congrArg (fun x ↦ B x i) (Fin.ext (by dsimp; omega)))).trans
        (Matrix.rank_transpose B)
    rw [hrk]; exact hC₁.2 B hB hB_ne
  obtain ⟨C, hC⟩ := exists_isFDRMC_upperTriBlock D' hC₁' hC₂ ψ hψ_rk
    (fun i j hij _ ⟨B, _, hBeq⟩ ↦ by
      subst hBeq
      change D.colHeight (Fin.cast hcols ⟨j.val, by omega⟩) ≤ i.val at hij
      rw [residualDiagramC_eq5_colHeight ha m] at hij
      have hdiv : (Fin.cast hcols ⟨j.val, by omega⟩).val / a < 4 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by dsimp; omega)
      have hdiv2 : (⟨(Fin.cast hcols ⟨j.val, by omega⟩).val / a, hdiv⟩ : Fin 4).val < 2 := by
        dsimp; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hrA_le : rA * a ≤
          a * patternResidualHeightC m ⟨(Fin.cast hcols ⟨j.val, by omega⟩).val / a, hdiv⟩ := by
        rw [mul_comm rA a]; exact Nat.mul_le_mul_left a (hpref _ hdiv2)
      have hge_rA : rA * a ≤ i.val := by
        rw [dite_eq_left_of_eq_true (eq_true hdiv)] at hij; omega
      change pad B i j = 0
      rw [hpad_apply, dite_eq_right_of_eq_false (eq_false (show ¬ i.val < rA * a by omega))])
    (fun _ j ↦ by
      change 4 * a ≤ D.colHeight (Fin.cast hcols ⟨2 * a + j.val, by omega⟩)
      rw [residualDiagramC_eq5_colHeight ha m]
      split_ifs with hdiv
      · have hdiv_ge : 2 ≤ (⟨(Fin.cast hcols ⟨2 * a + j.val, by omega⟩).val / a, hdiv⟩ :
            Fin 4).val :=
          (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by dsimp; omega)
        have h4 := hsuf _ hdiv_ge
        calc 4 * a = a * 4 := by ring
          _ ≤ a * patternResidualHeightC m _ := Nat.mul_le_mul_left a h4
      · omega)
    (fun i j hij A _ ↦ by
      change D.colHeight (Fin.cast hcols ⟨2 * a + j.val, by omega⟩) ≤ 4 * a + i.val at hij
      rw [residualDiagramC_eq5_colHeight ha m] at hij
      by_cases hj : off ≤ j.val
      · exfalso
        have hi_lt : i.val < 2 * a := i.isLt
        by_cases hdiv4 : (Fin.cast hcols ⟨2 * a + j.val, by omega⟩).val / a < 4
        · have hj_ge : (4 - rA) * a ≤ j.val := hj
          have hmul_sub : 2 * a + (4 - rA) * a = (6 - rA) * a := by
            rw [show 6 - rA = 2 + (4 - rA) by omega, Nat.add_mul]
          have hk_ge : 6 - rA ≤
              (⟨(Fin.cast hcols ⟨2 * a + j.val, by omega⟩).val / a, hdiv4⟩ : Fin 4).val :=
            (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by dsimp; omega)
          have h6 : 6 ≤ patternResidualHeightC m _ := hbr_full _ hk_ge
          rw [dite_eq_left_of_eq_true (eq_true hdiv4)] at hij
          nlinarith [i.isLt]
        · rw [dite_eq_right_of_eq_false (eq_false hdiv4)] at hij; omega
      · rw [hψ_apply, dite_eq_right_of_eq_false (eq_false hj)])
  have hmin : min (2 * a + 2 * a) (4 * a) = 2 * (a + a) := by omega
  rw [hmin] at hC
  exact ⟨C, hC⟩

private lemma exists_isFDRMC_residualDiagramC_eq5_ge4 (F : Type*) [Field F] [Finite F]
    {t : ℕ} (ht : Even t) (ht4 : 4 ≤ t) (m : Fin 8) :
    let _ : Fintype F := Fintype.ofFinite F
    ∃ C : Submodule F (Matrix (Fin (3 * t)) (Fin (5 * t - 2 * t)) F),
      IsFDRMC F (residualDiagramC 5 t m) (dimC 5 t (Fintype.card F) m) (2 * t) C := by
  dsimp only
  obtain ⟨a, rfl⟩ := ht
  have ha : 2 ≤ a := by omega
  let D := residualDiagramC 5 (a + a) m
  have hcolD := residualDiagramC_eq5_colHeight ha m
  have hdim_eq : dimC 5 (a + a) (@Fintype.card F (Fintype.ofFinite F)) m = match m with
      | 0 => 4 * a ^ 2 + 5 * a | 1 => 3 * a ^ 2 + 5 * a | 2 => 3 * a ^ 2 + 5 * a
      | 3 => 4 * a ^ 2 + 5 * a | 4 => 3 * a ^ 2 + 5 * a | 5 => 3 * a ^ 2 + 5 * a
      | 6 => 7 * a | 7 => 6 * a := by
    have h4a_pow : (a + a) ^ 2 = 4 * a ^ 2 := by ring
    dsimp [dimC]
    simp only [show a + a ≠ 2 by omega, ↓reduceIte]
    fin_cases m <;> dsimp
    · rw [h4a_pow, show 5 * (a + a) / 2 = 5 * a by omega]
    · rw [h4a_pow, show 3 * (4 * a ^ 2) / 4 = 3 * a ^ 2 by omega,
        show 5 * (a + a) / 2 = 5 * a by omega]
    · rw [h4a_pow, show 3 * (4 * a ^ 2) / 4 = 3 * a ^ 2 by omega,
        show 5 * (a + a) / 2 = 5 * a by omega]
    · rw [h4a_pow, show 5 * (a + a) / 2 = 5 * a by omega]
    · rw [h4a_pow, show 3 * (4 * a ^ 2) / 4 = 3 * a ^ 2 by omega,
        show 5 * (a + a) / 2 = 5 * a by omega]
    · rw [h4a_pow, show 3 * (4 * a ^ 2) / 4 = 3 * a ^ 2 by omega,
        show 5 * (a + a) / 2 = 5 * a by omega]
    · rw [show 7 * (a + a) / 2 = 7 * a by omega]
    · ring
  rw [hdim_eq]
  have helper_dropLeft {dim : ℕ}
      (hm_ge5 : ∀ k : Fin 4, 2 ≤ k.val → 5 ≤ patternResidualHeightC m k)
      (hval : a ^ 2 * patternResidualHeightC m 1 + a * patternResidualHeightC m 2 = dim) :
      ∃ C, IsFDRMC F D dim (2 * (a + a)) C := by
    refine dropLeftCols_isFDRMC_C D a (by omega) ?_
    have hcols5 : 5 * (a + a) - 2 * (a + a) - a = 5 * a := by omega
    let D5 := (D.dropLeftCols a).castDim rfl hcols5
    refine castDim_isFDRMC_C rfl hcols5.symm (D₁ := D5) (by ext c; simp [D5]) ?_
    have hcol5 : ∀ c : Fin (5 * a), 5 * a - (2 * (a + a) - 1) ≤ c.val →
        5 * a ≤ D5.colHeight c := by
      intro c hc
      rw [RectFerrersDiagram.colHeight_castDim, RectFerrersDiagram.colHeight_dropLeftCols, hcolD]
      have hdiv_ge : 2 ≤ (a + c.val) / a := by
        have h2a : 2 * a ≤ a + c.val := by omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr h2a
      split_ifs with h4
      · have h5 : 5 ≤ patternResidualHeightC m ⟨(a + c.val) / a, h4⟩ :=
          hm_ge5 ⟨(a + c.val) / a, h4⟩ hdiv_ge
        calc 5 * a = a * 5 := by ring
          _ ≤ a * patternResidualHeightC m ⟨(a + c.val) / a, h4⟩ := Nat.mul_le_mul_left a h5
      · omega
    obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F D5 (by omega : 5 * a ≤ 3 * (a + a))
      (by omega : 1 ≤ 2 * (a + a)) (by omega : 2 * (a + a) ≤ 5 * a) hcol5
    have hsum5 : (∑ c ∈ Finset.univ.filter (fun c : Fin (5 * a) ↦
        c.val < 5 * a - (2 * (a + a) - 1)), D5.colHeight c) = dim := by
      have hflt : Finset.univ.filter (fun c : Fin (5 * a) ↦ c.val < 5 * a - (2 * (a + a) - 1)) =
          insert ⟨a, by omega⟩ (Finset.univ.filter (fun c : Fin (5 * a) ↦ c.val < a)) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hflt, Finset.sum_insert (by simp)]
      have hc_a : D5.colHeight ⟨a, by omega⟩ = a * patternResidualHeightC m 2 := by
        rw [RectFerrersDiagram.colHeight_castDim, RectFerrersDiagram.colHeight_dropLeftCols, hcolD]
        have hdiv : (a + a) / a = 2 := by
          rw [show a + a = 2 * a by omega, Nat.mul_div_left _ (by omega)]
        simp only [Fin.val_cast, hdiv, show 2 < 4 by omega, ↓reduceDIte]; rfl
      have hlt_sum : ∑ c ∈ Finset.univ.filter (fun c : Fin (5 * a) ↦ c.val < a), D5.colHeight c =
          a * (a * patternResidualHeightC m 1) := by
        have hconst (c : Fin (5 * a))
            (hc : c ∈ Finset.univ.filter (fun c : Fin (5 * a) ↦ c.val < a)) :
            D5.colHeight c = a * patternResidualHeightC m 1 := by
          have hc_lt := (Finset.mem_filter.mp hc).2
          rw [RectFerrersDiagram.colHeight_castDim, RectFerrersDiagram.colHeight_dropLeftCols,
            hcolD]
          have hdiv : (a + (Fin.cast hcols5.symm c).val) / a = 1 := by
            have h1 : a + (Fin.cast hcols5.symm c).val = c.val + 1 * a := by dsimp; omega
            rw [h1, Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_zero_iff.mpr (Or.inr hc_lt), zero_add]
          have h14 : (a + (Fin.cast hcols5.symm c).val) / a < 4 := by rw [hdiv]; omega
          rw [dite_eq_left_of_eq_true (eq_true h14),
            patternResidualHeightC_congr (m := m) (hi := h14) (hj := (1 : Fin 4).isLt) hdiv]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          card_filter_lt_local_C (by omega), smul_eq_mul]
      rw [hc_a, hlt_sum, ← hval]; ring
    exact ⟨C, by rwa [hsum5] at hC⟩
  have helper_dropBottom (hm2 : 4 ≤ patternResidualHeightC m 1)
      (hm3 : 4 ≤ patternResidualHeightC m 2)
      (hm4 : patternResidualHeightC m 1 ≤ 4) (hm5 : patternResidualHeightC m 2 ≤ 4)
      (hm0 : patternResidualHeightC m 0 ≤ 3) (hm6 : 5 ≤ patternResidualHeightC m 3) :
      ∃ C, IsFDRMC F D (3 * a ^ 2 + 5 * a) (2 * (a + a)) C := by
    refine dropBottomRows_isFDRMC_C (m' := 5 * a) (by omega) D ?_
    have hcols6 : 5 * (a + a) - 2 * (a + a) = 6 * a := by omega
    let D6 := (D.clampShift (5 * a) (5 * (a + a) - 2 * (a + a)) 0).castDim rfl hcols6
    refine castDim_isFDRMC_C rfl hcols6.symm (D₁ := D6) (by ext c; simp [D6]) ?_
    have hcol6 (c : Fin (6 * a)) : D6.colHeight c =
        if c.val < a then a * patternResidualHeightC m 0
        else if c.val < 3 * a then 4 * a else 5 * a := by
      rw [RectFerrersDiagram.colHeight_castDim, RectFerrersDiagram.colHeight_clampShift]
      have hj : 0 + (Fin.cast hcols6.symm c).val < 5 * (a + a) - 2 * (a + a) := by
        dsimp; have := c.isLt; omega
      simp only [hj, ↓reduceDIte]
      change min (5 * a) (D.colHeight ⟨0 + (Fin.cast hcols6.symm c).val, hj⟩) = _
      rw [hcolD]
      have hcval : (0 + (Fin.cast hcols6.symm c).val) = c.val := Nat.zero_add _
      have hcval' : (⟨0 + (Fin.cast hcols6.symm c).val, hj⟩ :
          Fin (5 * (a + a) - 2 * (a + a))).val = c.val := hcval
      by_cases h1 : c.val < a
      · have hdiv : (⟨0 + (Fin.cast hcols6.symm c).val, hj⟩ :
            Fin (5 * (a + a) - 2 * (a + a))).val / a = 0 := by
          rw [hcval']; exact Nat.div_eq_zero_iff.mpr (Or.inr h1)
        have hdiv4 : (⟨0 + (Fin.cast hcols6.symm c).val, hj⟩ :
            Fin (5 * (a + a) - 2 * (a + a))).val / a < 4 := by rw [hdiv]; omega
        rw [dite_eq_left_of_eq_true (eq_true hdiv4),
          patternResidualHeightC_congr (m := m) (hi := hdiv4) (hj := (0 : Fin 4).isLt) hdiv]
        simp only [h1, ↓reduceIte]
        exact min_eq_right (by
          calc a * patternResidualHeightC m 0 ≤ a * 3 := Nat.mul_le_mul_left a hm0
            _ ≤ 5 * a := by omega)
      · by_cases h3 : c.val < 3 * a
        · have hc_ge : 1 * a ≤ c.val := by omega
          have hdiv_ge1 : 1 ≤ c.val / a := (Nat.le_div_iff_mul_le (by omega)).mpr hc_ge
          have hdiv_lt3 : c.val / a < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr h3
          have h12 : (⟨0 + (Fin.cast hcols6.symm c).val, hj⟩ :
              Fin (5 * (a + a) - 2 * (a + a))).val / a = 1 ∨
              (⟨0 + (Fin.cast hcols6.symm c).val, hj⟩ :
                Fin (5 * (a + a) - 2 * (a + a))).val / a = 2 := by
            rw [hcval']; omega
          have hdiv4 : (⟨0 + (Fin.cast hcols6.symm c).val, hj⟩ :
              Fin (5 * (a + a) - 2 * (a + a))).val / a < 4 := by
            rcases h12 with h | h <;> rw [h] <;> omega
          have hpk : patternResidualHeightC m ⟨_, hdiv4⟩ = 4 := by
            rcases h12 with h12 | h12
            · rw [patternResidualHeightC_congr (m := m) (hi := hdiv4) (hj := (1 : Fin 4).isLt) h12]
              change patternResidualHeightC m 1 = 4; omega
            · rw [patternResidualHeightC_congr (m := m) (hi := hdiv4) (hj := (2 : Fin 4).isLt) h12]
              change patternResidualHeightC m 2 = 4; omega
          rw [dite_eq_left_of_eq_true (eq_true hdiv4), hpk]
          simp only [h1, h3, ↓reduceIte]
          exact (min_eq_right (by omega)).trans (mul_comm a 4)
        · simp only [h1, h3, ↓reduceIte]
          split_ifs with h4
          · have hc_ge3 : 3 * a ≤ c.val := by omega
            have hdiv_ge3 : 3 ≤ c.val / a := (Nat.le_div_iff_mul_le (by omega)).mpr hc_ge3
            have hlt4 : c.val / a < 4 := by rw [← hcval']; exact h4
            have h3_eq : (⟨0 + (Fin.cast hcols6.symm c).val, hj⟩ :
                Fin (5 * (a + a) - 2 * (a + a))).val / a = 3 := by
              rw [hcval']; omega
            rw [patternResidualHeightC_congr (m := m) (hi := h4) (hj := (3 : Fin 4).isLt) h3_eq]
            exact min_eq_left (by
              calc 5 * a = a * 5 := by ring
                _ ≤ a * patternResidualHeightC m 3 := Nat.mul_le_mul_left a hm6)
          · exact min_eq_left (by omega)
    have hcolT : ∀ r : Fin (5 * a), 5 * a - (2 * (a + a) - 1) ≤ r.val →
        5 * a ≤ D6.transpose.colHeight r := by
      intro r hr; rw [RectFerrersDiagram.colHeight_transpose, rowWidth_eq_local_C]
      have hr_rev : r.rev.val < 4 * a - 1 := by rw [Fin.val_rev]; omega
      have hsub : Finset.univ.filter (fun c : Fin (6 * a) ↦ a ≤ c.val) ⊆
          Finset.univ.filter (fun c : Fin (6 * a) ↦ r.rev.val < D6.colHeight c) := by
        intro c hc; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hcol6]; have := (Finset.mem_filter.mp hc).2
        have hnot : ¬ c.val < a := by omega
        simp only [hnot, ↓reduceIte]; split_ifs <;> omega
      have hcard : (Finset.univ.filter (fun c : Fin (6 * a) ↦ a ≤ c.val)).card = 5 * a := by
        have hcompl := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun c : Fin (6 * a) ↦ a ≤ c.val)
        have hlt_eq : Finset.univ.filter (fun c : Fin (6 * a) ↦ ¬ a ≤ c.val) =
            Finset.univ.filter (fun c : Fin (6 * a) ↦ c.val < a) := by ext c; simp
        rw [hlt_eq, card_filter_lt_local_C (by omega), Finset.card_univ, Fintype.card_fin]
          at hcompl
        omega
      calc 5 * a = (Finset.univ.filter (fun c : Fin (6 * a) ↦ a ≤ c.val)).card := hcard.symm
        _ ≤ (Finset.univ.filter (fun c : Fin (6 * a) ↦ r.rev.val < D6.colHeight c)).card :=
          Finset.card_le_card hsub
    obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F D6.transpose
      (by omega : 5 * a ≤ 6 * a) (by omega : 1 ≤ 2 * (a + a)) (by omega : 2 * (a + a) ≤ 5 * a)
      hcolT
    have hnu : (∑ j ∈ Finset.univ.filter (fun j : Fin (5 * a) ↦ j.val < 5 * a - (2 * (a + a) - 1)),
          D6.transpose.colHeight j) =
        ∑ c ∈ Finset.univ.filter (fun c : Fin (6 * a) ↦
          c.val < 6 * a - (2 * (a + a) - 1 - (2 * (a + a) - 1))),
          (D6.colHeight c - (2 * (a + a) - 1)) := by
      have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin (5 * a) ↦
            j.val < 5 * a - (2 * (a + a) - 1)), D6.transpose.colHeight j) =
          D6.transpose.nuAt (2 * (a + a)) 0 := (D6.transpose.nuAt_zero (2 * (a + a))).symm
      rw [h1, D6.nuAt_transpose (by omega : 0 < 2 * (a + a)),
        show 2 * (a + a) - 1 - 0 = 2 * (a + a) - 1 by omega, D6.nuAt_def,
        show 2 * (a + a) - 1 - (2 * (a + a) - 1) = 0 by omega]
    rw [hnu] at hC
    have hsum : (∑ c ∈ Finset.univ.filter (fun c : Fin (6 * a) ↦
        c.val < 6 * a - (2 * (a + a) - 1 - (2 * (a + a) - 1))),
        (D6.colHeight c - (2 * (a + a) - 1))) = 3 * a ^ 2 + 5 * a := by
      have hall : Finset.univ.filter (fun c : Fin (6 * a) ↦
          c.val < 6 * a - (2 * (a + a) - 1 - (2 * (a + a) - 1))) = Finset.univ := by ext c; simp
      rw [hall, show 2 * (a + a) - 1 = 4 * a - 1 by omega]
      let S₀ := Finset.univ.filter (fun c : Fin (6 * a) ↦ c.val < a)
      let S₁ := Finset.univ.filter (fun c : Fin (6 * a) ↦ a ≤ c.val ∧ c.val < 3 * a)
      let S₂ := Finset.univ.filter (fun c : Fin (6 * a) ↦ 3 * a ≤ c.val)
      have hunion : (Finset.univ : Finset (Fin (6 * a))) = S₀ ∪ (S₁ ∪ S₂) := by
        ext c; simp only [S₀, S₁, S₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_or_ge c.val a with h1 | h1
        · exact Or.inl h1
        · rcases lt_or_ge c.val (3 * a) with h2 | h2
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr h2)
      have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun c h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2; omega
      have hd0 : Disjoint S₀ (S₁ ∪ S₂) := Finset.disjoint_left.mpr fun c h0 h12 ↦ by
        have := (Finset.mem_filter.mp h0).2
        rcases Finset.mem_union.mp h12 with h1 | h2
        · have := (Finset.mem_filter.mp h1).2.1; omega
        · have := (Finset.mem_filter.mp h2).2; omega
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hd0, Finset.sum_union hd12]
      have hsum0 : ∑ c ∈ S₀, (D6.colHeight c - (4 * a - 1)) = 0 := by
        have hzero (c : Fin (6 * a)) (hc : c ∈ S₀) : D6.colHeight c - (4 * a - 1) = 0 := by
          have hc_lt := (Finset.mem_filter.mp hc).2
          rw [hcol6]; simp only [hc_lt, ↓reduceIte]
          have : a * patternResidualHeightC m 0 ≤ 3 * a := by
            rw [mul_comm 3 a]; exact Nat.mul_le_mul_left a hm0
          omega
        exact Finset.sum_eq_zero hzero
      have hsum1 : ∑ c ∈ S₁, (D6.colHeight c - (4 * a - 1)) = 2 * a := by
        have hconst (c : Fin (6 * a)) (hc : c ∈ S₁) : D6.colHeight c - (4 * a - 1) = 1 := by
          rcases (Finset.mem_filter.mp hc).2 with ⟨hc1, hc3⟩
          rw [hcol6]; simp only [show ¬ c.val < a by omega, ↓reduceIte, hc3]; omega
        have hcard1 : S₁.card = 2 * a := by
          have := card_filter_Ico_local_C (n := 6 * a) (a := a) (b := 3 * a) (by omega) (by omega)
          change S₁.card = 3 * a - a at this; omega
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard1, smul_eq_mul, mul_one]
      have hsum2 : ∑ c ∈ S₂, (D6.colHeight c - (4 * a - 1)) = 3 * a * (a + 1) := by
        have hconst (c : Fin (6 * a)) (hc : c ∈ S₂) : D6.colHeight c - (4 * a - 1) = a + 1 := by
          have hc3 := (Finset.mem_filter.mp hc).2
          rw [hcol6]; simp [show ¬ c.val < a by omega, show ¬ c.val < 3 * a by omega]; omega
        have hcard2 : S₂.card = 3 * a := by
          have := card_filter_Ico_local_C (n := 6 * a) (a := 3 * a) (b := 6 * a) (by omega) le_rfl
          have heq : S₂ =
              Finset.univ.filter (fun c : Fin (6 * a) ↦ 3 * a ≤ c.val ∧ c.val < 6 * a) := by
            ext c; simp [S₂]
          rw [heq, this]; omega
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard2, smul_eq_mul]
      rw [hsum0, zero_add, hsum1, hsum2]; ring
    exact (exists_isFDRMC_transpose_iff D6 (3 * a ^ 2 + 5 * a) (2 * (a + a))).mp
      ⟨C, by rwa [hsum] at hC⟩
  fin_cases m
  · exact helper_dropLeft (by decide) (by
      dsimp; rw [show patternResidualHeightC 0 1 = 4 by decide,
        show patternResidualHeightC 0 2 = 5 by decide]; ring)
  · exact helper_dropLeft (by decide) (by
      dsimp; rw [show patternResidualHeightC 1 1 = 3 by decide,
        show patternResidualHeightC 1 2 = 5 by decide]; ring)
  · exact helper_dropBottom (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact helper_dropLeft (by decide) (by
      dsimp; rw [show patternResidualHeightC 3 1 = 4 by decide,
        show patternResidualHeightC 3 2 = 5 by decide]; ring)
  · exact helper_dropLeft (by decide) (by
      dsimp; rw [show patternResidualHeightC 4 1 = 3 by decide,
        show patternResidualHeightC 4 2 = 5 by decide]; ring)
  · exact helper_dropBottom (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · obtain ⟨C, hC⟩ := exists_isFDRMC_residualDiagramC_eq5_ge4_upperTri F ha 6
      (by omega : 2 ≤ 3) (by omega : 3 ≤ 4) (by decide) (by decide) (by decide)
    exact ⟨C, by rw [show 3 * a + 4 * a = 7 * a by ring] at hC; exact hC⟩
  · obtain ⟨C, hC⟩ := exists_isFDRMC_residualDiagramC_eq5_ge4_upperTri F ha 7
      (by omega : 2 ≤ 2) (by omega : 2 ≤ 4) (by decide) (by decide) (by decide)
    exact ⟨C, by rw [show 2 * a + 4 * a = 6 * a by ring] at hC; exact hC⟩

/-- Unified existence of an `[\mathcal{F}_{m+1}, dimC n t q m, 2t]_q` FDRMC for every $n \ge 5$,
even $t \ge 2$, and $m \in \text{Fin } 8$ (Section 3.2.2, lines 689–764). -/
theorem exists_isFDRMC_residualDiagramC (F : Type*) [Field F] [Finite F]
    {n t : ℕ} (hn : 5 ≤ n) (ht : Even t) (ht2 : 2 ≤ t) (m : Fin 8) :
    let _ : Fintype F := Fintype.ofFinite F
    ∃ C : Submodule F (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F),
      IsFDRMC F (residualDiagramC n t m) (dimC n t (Fintype.card F) m) (2 * t) C := by
  dsimp only
  by_cases hn6 : 6 ≤ n
  · have hdim : dimC n t (@Fintype.card F (Fintype.ofFinite F)) m = dimC n t 0 m := by
      dsimp [dimC]; simp [hn6]
    rw [hdim]
    exact exists_isFDRMC_residualDiagramC_ge6 F hn6 ht ht2 m
  · have hn5 : n = 5 := by omega
    subst hn5
    by_cases ht_eq : t = 2
    · subst ht_eq
      exact exists_isFDRMC_residualDiagramC_eq5_t2 F m
    · have ht4 : 4 ≤ t := by obtain ⟨a, rfl⟩ := ht; omega
      exact exists_isFDRMC_residualDiagramC_eq5_ge4 F ht ht4 m

/-- Exact closed-form formula for $|\mathscr{C}|$ across all six parameter regimes
(Section 3.2.2, lines 765–775). -/
@[expose] def cardCFormula (n t q : ℕ) : ℕ :=
  let N :=
    q ^ ((t ^ 2 + t) * n - (13 * t ^ 2 / 4 + 5 * t / 2)) +
    q ^ ((t ^ 2 + t) * n - (13 * t ^ 2 / 4 + 3 * t)) +
    2 * q ^ ((t ^ 2 + t) * n - (7 * t ^ 2 / 2 + 5 * t / 2)) +
    2 * q ^ ((t ^ 2 + t) * n - (7 * t ^ 2 / 2 + 3 * t)) +
    q ^ ((t ^ 2 + t) * n - (15 * t ^ 2 / 4 + 5 * t / 2)) +
    q ^ ((t ^ 2 + t) * n - (15 * t ^ 2 / 4 + 3 * t))
  if 6 ≤ n then
    if t = 2 then
      if 3 ≤ q then q ^ (6 * n - 18) + 3 * q ^ (6 * n - 19) + 3 * q ^ (6 * n - 20) +
          q ^ (6 * n - 21)
      else q ^ (6 * n - 18) + 3 * q ^ (6 * n - 19)
    else N
  else
    if t = 2 then
      if 3 ≤ q then q ^ 12 + 5 * q ^ 10 + 2 * q ^ 9
      else q ^ 12 + 3 * q ^ 10
    else
      2 * q ^ (t ^ 2 + 5 * t / 2) + 4 * q ^ (3 * t ^ 2 / 4 + 5 * t / 2) +
        q ^ (7 * t / 2) + q ^ (3 * t)

private lemma mem_codeC_iff_local {F : Type*} [Field F] {n t q : ℕ}
    (N : Fin 8 → Matrix (Fin t) (Fin t) F)
    (D_C : Fin 8 → Set (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F))
    (U : Submodule F (Fin ((n + 3) * t) → F)) :
    U ∈ codeC n t q N D_C ↔ ∃ m ∈ classCIndices q t,
      U ∈ echelonLiftedCode (idVecC n t m)
        (combineQuasiPendingMatrix (w := idVecC n t m) (padLeftZeroMatrix (N m)) '' D_C m) := by
  change U ∈ ⋃ m ∈ classCIndices q t, echelonLiftedCode (idVecC n t m)
    (combineQuasiPendingMatrix (w := idVecC n t m) (padLeftZeroMatrix (N m)) '' D_C m) ↔ _
  simp only [Set.mem_iUnion, exists_prop]

private lemma echelonLiftedCode_eq_image_local_C {F : Type*} [Field F] {n : ℕ}
    (v : Fin n → Fin 2) (S : Set (Matrix (Fin (binWeight v)) (Fin (n - binWeight v)) F)) :
    echelonLiftedCode v S = echelonLift v '' S := rfl

private lemma classCIndices_def_local (q t : ℕ) :
    classCIndices q t =
      if 8 ≤ q ^ t then Finset.univ else Finset.univ.filter (fun m : Fin 8 ↦ m.val < 4) := rfl

private lemma classCIndices_lt8 {q t : ℕ} (h : q ^ t < 8) :
    classCIndices q t = Finset.univ.filter (fun m : Fin 8 ↦ m.val < 4) := by
  rw [classCIndices_def_local, ite_eq_right (fun hle ↦ absurd hle (not_le.mpr h))]

private lemma classCIndices_ge8 {q t : ℕ} (h : 8 ≤ q ^ t) :
    classCIndices q t = Finset.univ := by
  rw [classCIndices_def_local]; split_ifs; rfl

private lemma sum_pow_dimC_eq_cardCFormula {n t q : ℕ} (hn : 5 ≤ n) (ht : Even t) (ht2 : 2 ≤ t)
    (hq : 2 ≤ q) :
    (∑ m ∈ classCIndices q t, q ^ dimC n t q m) = cardCFormula n t q := by
  by_cases hqt : 8 ≤ q ^ t
  · rw [classCIndices_ge8 hqt, Fin.sum_univ_eight]
    by_cases hn6 : 6 ≤ n
    · by_cases ht_eq : t = 2
      · subst ht_eq
        have hq3 : 3 ≤ q := by
          by_contra hq2; have : q = 2 := by omega
          subst this; omega
        simp [dimC, cardCFormula, hn6, hq3]; ring
      · simp [dimC, cardCFormula, hn6, ht_eq]; ring
    · have hn5 : n = 5 := by omega
      subst hn5
      by_cases ht_eq : t = 2
      · subst ht_eq
        have hq3 : 3 ≤ q := by
          by_contra hq2; have : q = 2 := by omega
          subst this; omega
        have hq_ne2 : q ≠ 2 := by omega
        simp [dimC, cardCFormula, hq3, hq_ne2]; ring
      · simp [dimC, cardCFormula, ht_eq]; ring
  · have hqt_lt : q ^ t < 8 := lt_of_not_ge hqt
    have ht_eq : t = 2 := by
      obtain ⟨a, rfl⟩ := ht
      by_contra hne
      have ha2 : 2 ≤ a := by omega
      have : 16 ≤ q ^ (a + a) := calc
        16 = 2 ^ 4 := by decide
        _ ≤ q ^ 4 := Nat.pow_le_pow_left hq 4
        _ ≤ q ^ (a + a) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    subst ht_eq
    have hq2 : q = 2 := by
      by_contra hne
      have : 9 ≤ q ^ 2 := calc
        9 = 3 ^ 2 := by decide
        _ ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    subst hq2
    rw [classCIndices_lt8 hqt_lt]
    have h4 : Finset.univ.filter (fun m : Fin 8 ↦ m.val < 4) = {0, 1, 2, 3} := by decide
    rw [h4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    by_cases hn6 : 6 ≤ n
    · simp only [dimC, cardCFormula, hn6, ↓reduceIte]
      have h32 : ¬ 3 ≤ 2 := by omega
      simp only [h32, ↓reduceIte]
      have h13 : 13 * 2 ^ 2 / 4 + 5 * 2 / 2 = 18 := by decide
      have h13b : 13 * 2 ^ 2 / 4 + 3 * 2 = 19 := by decide
      have h7 : 7 * 2 ^ 2 / 2 + 5 * 2 / 2 = 19 := by decide
      have h6n : (2 ^ 2 + 2) * n = 6 * n := by ring
      rw [h6n, h13, h13b, h7]
      have h1 : 6 * n - 18 = 6 * n - 19 + 1 := by omega
      rw [h1, Nat.pow_succ]; ring
    · have hn5 : n = 5 := by omega
      subst hn5; decide

private lemma ncard_biUnion_finset_C {α β : Type*} (T : Finset α)
    (S : α → Set β) (hdisj : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (S a) (S b))
    (hfin : ∀ a ∈ T, (S a).Finite) :
    (⋃ a ∈ T, S a).ncard = ∑ a ∈ T, (S a).ncard := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (S a) (⋃ b ∈ T, S b) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb ↦
        hdisj a (Finset.mem_insert_self a T) b (Finset.mem_insert_of_mem hb) fun hab ↦
          ha (hab ▸ hb)
    have hfin_T : (⋃ b ∈ T, S b).Finite :=
      T.finite_toSet.biUnion fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)
    rw [Set.ncard_union_eq hdisj_a (hfin a (Finset.mem_insert_self a T)) hfin_T,
      ih (fun x hx y hy hxy ↦ hdisj x (Finset.mem_insert_of_mem hx) y
        (Finset.mem_insert_of_mem hy) hxy)
        (fun x hx ↦ hfin x (Finset.mem_insert_of_mem hx))]

/-- Exact closed-form cardinality $|\mathscr{C}| = \mathrm{cardCFormula}\,n\,t\,q$ for the
third code component $\mathscr{C}$ (Section 3.2.2, lines 765–775). -/
theorem ncard_codeC_eq {F : Type*} [Field F] [Finite F]
    {n t : ℕ} (hn : 5 ≤ n) (ht : Even t) (ht2 : 2 ≤ t)
    (N : Fin 8 → Matrix (Fin t) (Fin t) F)
    (D_C : Fin 8 → Set (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F))
    (hD_C_sub : let _ : Fintype F := Fintype.ofFinite F
      ∀ m ∈ classCIndices (Fintype.card F) t,
        D_C m ⊆ ((residualDiagramC n t m).matrixSpace F : Set _))
    (hD_C_card : let _ : Fintype F := Fintype.ofFinite F
      ∀ m ∈ classCIndices (Fintype.card F) t,
        (D_C m).ncard = Fintype.card F ^ dimC n t (Fintype.card F) m) :
    let _ : Fintype F := Fintype.ofFinite F
    (codeC n t (Fintype.card F) N D_C).ncard = cardCFormula n t (Fintype.card F) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card.nat_succ_le
  have hwt : ∀ m : Fin 8, binWeight (idVecC n t m) = 3 * t :=
    fun m ↦ binWeight_idVecC (by omega) ht ht2 m
  have hdisj : ∀ m₁ ∈ classCIndices (Fintype.card F) t,
      ∀ m₂ ∈ classCIndices (Fintype.card F) t, m₁ ≠ m₂ →
      Disjoint
        (echelonLiftedCode (idVecC n t m₁)
          (combineQuasiPendingMatrix (w := idVecC n t m₁) (padLeftZeroMatrix (N m₁)) '' D_C m₁))
        (echelonLiftedCode (idVecC n t m₂)
          (combineQuasiPendingMatrix (w := idVecC n t m₂)
            (padLeftZeroMatrix (N m₂)) '' D_C m₂)) := by
    intro m₁ hm₁ m₂ hm₂ hne
    rw [Set.disjoint_left]; rintro U ⟨A₁, ⟨R₁, hR₁, rfl⟩, rfl⟩ ⟨A₂, ⟨R₂, hR₂, rfl⟩, heq⟩
    have h₁ := identifyingVec_echelonLift (idVecC n t m₁)
      (combineQuasiPendingMatrix_mem_matrixSpace_idVecC (by omega) ht ht2 m₁ (N m₁)
        (hD_C_sub m₁ hm₁ hR₁))
    have h₂ := identifyingVec_echelonLift (idVecC n t m₂)
      (combineQuasiPendingMatrix_mem_matrixSpace_idVecC (by omega) ht ht2 m₂ (N m₂)
        (hD_C_sub m₂ hm₂ hR₂))
    rw [← heq] at h₁
    have hd := hammingDist_idVecC_ge (n := n) (by omega) ht ht2 hne
    rw [h₁.symm.trans h₂, hammingDist_self] at hd; omega
  have hcard_each : ∀ m ∈ classCIndices (Fintype.card F) t,
      (echelonLiftedCode (idVecC n t m)
        (combineQuasiPendingMatrix (w := idVecC n t m)
          (padLeftZeroMatrix (N m)) '' D_C m)).ncard =
        Fintype.card F ^ dimC n t (Fintype.card F) m := by
    intro m hm
    rw [echelonLiftedCode_eq_image_local_C,
      Set.ncard_image_of_injective _ (echelonLift_injective _),
      Set.ncard_image_of_injective _
        (combineQuasiPendingMatrix_injective (by omega) (hwt m) (padLeftZeroMatrix (N m)))]
    exact hD_C_card m hm
  have hcode_eq : codeC n t (Fintype.card F) N D_C =
      ⋃ m ∈ classCIndices (Fintype.card F) t,
        echelonLiftedCode (idVecC n t m)
          (combineQuasiPendingMatrix (w := idVecC n t m) (padLeftZeroMatrix (N m)) '' D_C m) := by
    ext U; rw [mem_codeC_iff_local]
    exact ⟨fun ⟨m, hm, hU⟩ ↦ Set.mem_biUnion hm hU, fun hU ↦ by simpa using hU⟩
  change (codeC n t (Fintype.card F) N D_C).ncard = cardCFormula n t (Fintype.card F)
  rw [hcode_eq]
  rw [ncard_biUnion_finset_C (classCIndices (Fintype.card F) t)
    (fun m ↦ echelonLiftedCode (idVecC n t m)
      (combineQuasiPendingMatrix (w := idVecC n t m) (padLeftZeroMatrix (N m)) '' D_C m))
    hdisj (fun m _ ↦ ((Set.toFinite (D_C m)).image _).image _)]
  rw [Finset.sum_congr rfl hcard_each, sum_pow_dimC_eq_cardCFormula hn ht ht2 hq2]

end Papers.arxiv_2510_27071

