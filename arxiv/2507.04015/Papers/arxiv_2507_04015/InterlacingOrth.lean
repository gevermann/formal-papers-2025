module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04015.EPGMoves
public import Papers.arxiv_2507_04015.KitaevSDP

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Interlacing Unitaries for Case 1 and Case 2 EPG Moves

Implements Mochon's explicit real-orthogonal matrices for pure Case 1 (`m × m`) and Case 2
(`(n + 1) × (n + 1)`) interlacing moves via derivative-free Lagrange interpolation identities,
together with the 3-cycle branch-split/merge embedding `moveUnitary` on `LocalWire M` satisfying:

1. `moveUnitary ∈ unitaryGroup (LocalWire M) ℂ`,
2. Exact amplitude transition `V |√μ_next⟩ = |√μ_prev⟩`,
3. Exact Kitaev dual operator monotonicity `Vᴴ diag(D_prev) V ≤ diag(D_next)`.
-/

namespace Papers.arxiv_2507_04015

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix Polynomial

/-! ### Part 1: Polynomial & Lagrange Interpolation Helpers -/

private lemma prodB_ne_zero {m : ℕ} {x : Fin m → ℝ} (hx : StrictMono x) (r : Fin m) :
    prodB x r ≠ 0 := by
  rw [prodB_eq]
  exact Finset.prod_ne_zero_iff.mpr (fun s hs =>
    sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hs).1 (hx.injective h.symm)))

private lemma prodA_ne_zero {m : ℕ} {x : Fin m → ℝ} (hx : StrictMono x) (r : Fin m) :
    prodA x r ≠ 0 := by
  rw [prodA_eq]
  exact Finset.prod_ne_zero_iff.mpr (fun s hs =>
    sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hs).1 (hx.injective h)))

private lemma prodB_eq_neg_pow_prodA {m : ℕ} (x : Fin m → ℝ) (r : Fin m) :
    prodB x r = (-1 : ℝ) ^ (m - 1) * prodA x r := by
  rw [prodB_eq, prodA_eq]
  have h1 : ∀ s ∈ (Finset.univ : Finset (Fin m)).erase r, x r - x s = (-1 : ℝ) * (x s - x r) :=
    fun s _ => by ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]

private lemma lagrange_eval_pos {m : ℕ} {x : Fin m → ℝ} (hx : StrictMono x)
    {P : Polynomial ℝ} (hdeg : P.natDegree < m) :
    P = ∑ r : Fin m, C (P.eval (x r) / prodB x r) *
      ∏ s ∈ (Finset.univ : Finset (Fin m)).erase r, (X - C (x s)) := by
  classical
  let R : Polynomial ℝ := ∑ r : Fin m, C (P.eval (x r) / prodB x r) *
    ∏ s ∈ (Finset.univ : Finset (Fin m)).erase r, (X - C (x s))
  have hterm_deg : ∀ r : Fin m,
      (C (P.eval (x r) / prodB x r) *
        ∏ s ∈ (Finset.univ : Finset (Fin m)).erase r, (X - C (x s))).natDegree ≤ m - 1 := by
    intro r
    have hprod_deg : (∏ s ∈ (Finset.univ : Finset (Fin m)).erase r,
        (X - C (x s))).natDegree ≤ m - 1 := by
      refine le_trans (natDegree_prod_le _ _) ?_
      have h1 : ∀ s ∈ (Finset.univ : Finset (Fin m)).erase r,
          (X - C (x s) : Polynomial ℝ).natDegree = 1 := fun s _ => natDegree_X_sub_C (x s)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    exact le_trans (natDegree_C_mul_le _ _) hprod_deg
  have hR_deg : R.natDegree ≤ m - 1 := natDegree_sum_le_of_forall_le _ _ (fun r _ => hterm_deg r)
  have hdiff_deg : (P - R).natDegree < m := by
    have hm : 0 < m := by omega
    exact lt_of_le_of_lt (natDegree_sub_le P R) (max_lt hdeg (by omega))
  have hdiff_root : ∀ r0 : Fin m, (P - R).IsRoot (x r0) := by
    intro r0
    change (P - R).eval (x r0) = 0
    rw [eval_sub, sub_eq_zero]
    symm
    dsimp only [R]
    rw [← coe_evalRingHom, map_sum, Finset.sum_eq_single r0]
    · rw [map_mul, map_prod]
      have hprod : ∏ s ∈ (Finset.univ : Finset (Fin m)).erase r0,
          (evalRingHom (x r0)) (X - C (x s)) = prodB x r0 := by
        rw [prodB_eq]
        refine Finset.prod_congr rfl (fun s _ => by simp [coe_evalRingHom])
      rw [hprod]
      simp only [coe_evalRingHom, eval_C]
      exact div_mul_cancel₀ _ (prodB_ne_zero hx r0)
    · intro r _ hrne
      rw [map_mul, map_prod]
      have hr0_mem : r0 ∈ (Finset.univ : Finset (Fin m)).erase r :=
        Finset.mem_erase.mpr ⟨hrne.symm, Finset.mem_univ r0⟩
      have hzero : ∏ s ∈ (Finset.univ : Finset (Fin m)).erase r,
          (evalRingHom (x r0)) (X - C (x s)) = 0 :=
        Finset.prod_eq_zero hr0_mem (by simp [coe_evalRingHom])
      rw [hzero, mul_zero]
    · intro h; exact (h (Finset.mem_univ r0)).elim
  have hzero : P - R = 0 := by
    by_contra hne
    have hcard_le : (P - R).roots.toFinset.card ≤ (P - R).natDegree :=
      le_trans (Multiset.toFinset_card_le _) (card_roots' (P - R))
    have hsub : (Finset.univ.image x) ⊆ (P - R).roots.toFinset := by
      intro v hv
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
      rw [Multiset.mem_toFinset, mem_roots hne]
      exact hdiff_root r
    have hcard_img : (Finset.univ.image x).card = m := by
      rw [Finset.card_image_of_injective _ hx.injective, Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card hsub
    omega
  exact sub_eq_zero.mp hzero

private lemma prod_X_sub_C_monic {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ S, (X - C (f i))).Monic :=
  monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (f i))

private lemma prod_X_sub_C_natDegree {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ S, (X - C (f i))).natDegree = S.card := by
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (f i))]
  have h1 : ∀ i ∈ S, (X - C (f i) : Polynomial ℝ).natDegree = 1 :=
    fun i _ => natDegree_X_sub_C (f i)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

private lemma prod_X_sub_C_coeff_sub_one {ι : Type*}
    (S : Finset ι) (f : ι → ℝ) (hS : 1 ≤ S.card) :
    (∏ i ∈ S, (X - C (f i))).coeff (S.card - 1) = -∑ i ∈ S, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hS
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hsub : s.card + 1 - 1 = s.card := by omega
    rw [hsub]
    set P : Polynomial ℝ := ∏ i ∈ s, (X - C (f i))
    have hP_monic : P.Monic := prod_X_sub_C_monic s f
    have hP_deg : P.natDegree = s.card := prod_X_sub_C_natDegree s f
    have hP_lc : P.coeff s.card = 1 := by rw [← hP_deg]; exact hP_monic.leadingCoeff
    rw [sub_mul, coeff_sub, coeff_C_mul, hP_lc, mul_one]
    by_cases hs : s.card = 0
    · have hs_emp : s = ∅ := Finset.card_eq_zero.mp hs
      subst hs_emp; simp [P]
    · have hs1 : 1 ≤ s.card := by omega
      have hX : (X * P).coeff s.card = P.coeff (s.card - 1) := by
        have hsc : s.card = (s.card - 1) + 1 := by omega
        conv_lhs => rw [hsc]
        exact coeff_X_mul P (s.card - 1)
      rw [hX, ih hs1]; ring

private lemma natDegree_lt_of_coeff_ge {P : Polynomial ℝ} {d : ℕ} (hd : 0 < d)
    (hdeg : P.natDegree ≤ d) (hc : P.coeff d = 0) : P.natDegree < d := by
  by_contra hge
  have heq : P.natDegree = d := by omega
  have hne : P ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at heq; omega
  have hlc : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hne
  rw [heq] at hlc
  exact hlc hc

private lemma sign_prod_interlacing_lt {m : ℕ} (f : Fin m → ℝ) (k : ℕ)
    (hneg : ∀ i : Fin m, i.1 < k → f i < 0) (hpos : ∀ i : Fin m, k ≤ i.1 → 0 < f i)
    (hk : k ≤ m) :
    0 < (-1 : ℝ) ^ k * ∏ i : Fin m, f i := by
  have hsplit : ∏ i : Fin m, f i =
      (∏ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), f i) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬(i.1 < k)), f i) :=
    (Finset.prod_filter_mul_prod_filter_not Finset.univ _ _).symm
  rw [hsplit]
  let Sf := Finset.univ.filter (fun i : Fin m => i.1 < k)
  have hcard : Sf.card = k := by
    let g : Fin k → Fin m := fun j => ⟨j.1, lt_of_lt_of_le j.2 hk⟩
    have hg_inj : Function.Injective g := fun a b hab =>
      Fin.ext (by simpa [g] using congr_arg Fin.val hab)
    have heq : Sf = Finset.univ.image g := by
      ext i; simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi => ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, by rintro ⟨j, rfl⟩; exact j.2⟩
    rw [heq, Finset.card_image_of_injective Finset.univ hg_inj, Finset.card_univ, Fintype.card_fin]
  have h1 : 0 < (-1 : ℝ) ^ k * ∏ i ∈ Sf, f i := by
    have hpow : (-1 : ℝ) ^ k = ∏ _i ∈ Sf, (-1 : ℝ) := by rw [Finset.prod_const, hcard]
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_pos (fun i hi => by
      have := hneg i (Finset.mem_filter.mp hi).2; linarith)
  have h2 : 0 < ∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬(i.1 < k)), f i :=
    Finset.prod_pos (fun i hi => hpos i (by have := (Finset.mem_filter.mp hi).2; omega))
  rw [← mul_assoc]
  exact mul_pos h1 h2

/-! ### Part 2: Exact Real-Orthogonal Matrix for Case 1 (`m × m`) -/

public lemma case1_strictMono {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ i : Fin m, a i < b i)
    (hba : ∀ (i : ℕ) (hi : i + 1 < m), b ⟨i, by omega⟩ < a ⟨i + 1, hi⟩) :
    StrictMono a ∧ StrictMono b ∧
    (∀ i j : Fin m, i.1 ≤ j.1 → a i < b j) ∧
    (∀ i j : Fin m, j.1 < i.1 → b j < a i) := by
  have ha_step : ∀ (i : ℕ) (hi : i + 1 < m), a ⟨i, by omega⟩ < a ⟨i + 1, hi⟩ :=
    fun i hi => lt_trans (hab ⟨i, by omega⟩) (hba i hi)
  have hb_step : ∀ (i : ℕ) (hi : i + 1 < m), b ⟨i, by omega⟩ < b ⟨i + 1, hi⟩ :=
    fun i hi => lt_trans (hba i hi) (hab ⟨i + 1, hi⟩)
  have ha_mono : StrictMono a := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    induction d generalizing i j with
    | zero =>
      have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by omega)
      rw [hj]; exact ha_step i.1 (by omega)
    | succ d ih =>
      let mid : Fin m := ⟨i.1 + 1, by omega⟩
      exact lt_trans (ha_step i.1 (by omega))
        (@ih mid j (by simp only [Fin.lt_def, mid]; omega) (by simp only [mid]; omega))
  have hb_mono : StrictMono b := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    induction d generalizing i j with
    | zero =>
      have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by omega)
      rw [hj]; exact hb_step i.1 (by omega)
    | succ d ih =>
      let mid : Fin m := ⟨i.1 + 1, by omega⟩
      exact lt_trans (hb_step i.1 (by omega))
        (@ih mid j (by simp only [Fin.lt_def, mid]; omega) (by simp only [mid]; omega))
  refine ⟨ha_mono, hb_mono, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_eq_of_le hij with hlt | heq
    · exact lt_trans (hab i) (hb_mono hlt)
    · have : i = j := Fin.ext heq; rw [this]; exact hab j
  · intro i j hji
    have hlt1 : j.1 + 1 < m := by omega
    have hle : j.1 + 1 ≤ i.1 := by omega
    have hstep := hba j.1 hlt1
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact lt_trans hstep (ha_mono (show (⟨j.1 + 1, hlt1⟩ : Fin m) < i from hlt))
    · have : (⟨j.1 + 1, hlt1⟩ : Fin m) = i := Fin.ext heq
      rwa [this] at hstep

/-- Exact `m × m` real orthogonal matrix `U` for a Case 1 interlacing move
(`a_0 < b_0 < ... < b_{m-1}`):
- `Uᵀ * U = 1`, `U * Uᵀ = 1`,
- `U *ᵥ √p = √q`,
- `Uᵀ * diag(b) * U - diag(a) = |u⟩⟨u|` (hence PSD on `ℂ`). -/
public theorem case1_orth_matrix {m : ℕ} (hm : 1 ≤ m) {a b : Fin m → ℝ}
    (hab : ∀ i : Fin m, a i < b i)
    (hba : ∀ (i : ℕ) (hi : i + 1 < m), b ⟨i, by omega⟩ < a ⟨i + 1, hi⟩)
    (poly : Polynomial ℝ) (hdeg : poly.natDegree ≤ m - 1) :
    let p : Fin m → ℝ := fun i => (poly.eval (-a i)) ^ 2 / (prodA a i * crossA a b i)
    let q : Fin m → ℝ := fun j => (poly.eval (-b j)) ^ 2 / (crossB a b j * prodB b j)
    ∃ U : Matrix (Fin m) (Fin m) ℝ,
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      (∀ i, 0 ≤ p i) ∧ (∀ j, 0 ≤ q j) ∧
      (∀ j, ∑ i, U j i * Real.sqrt (p i) = Real.sqrt (q j)) ∧
      ∃ u : Fin m → ℝ, ∀ i₁ i₂,
        (∑ j, U j i₁ * b j * U j i₂) - (if i₁ = i₂ then a i₁ else 0) = u i₁ * u i₂ := by
  intro p q
  obtain ⟨ha, hb, hab_le, hba_lt⟩ := case1_strictMono hab hba
  -- Signs of `prodA, crossA, crossB, prodB`
  have hprodA_sign : ∀ i : Fin m, 0 < (-1 : ℝ) ^ i.1 * prodA a i := fun i => by
    rw [prodA_eq]
    have hpos := sign_prod_interlacing_lt (fun l : Fin m => if l = i then 1 else a l - a i) i.1
      (fun l hl => by
        have hne : l ≠ i := fun h => by rw [h] at hl; omega
        simp only [hne, ite_false]; linarith [ha (show l < i from hl)])
      (fun l hl => by
        by_cases hli : l = i
        · simp [hli]
        · simp only [hli, ite_false]; linarith [ha (show i < l by
            change i.1 < l.1; have : i.1 ≠ l.1 := fun h => hli (Fin.ext h.symm); omega)])
      (by omega)
    have heq : ∏ l : Fin m, (if l = i then 1 else a l - a i) =
        ∏ l ∈ Finset.univ.erase i, (a l - a i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [ite_true, one_mul]
      exact Finset.prod_congr rfl (fun l hl => by simp [(Finset.mem_erase.mp hl).1])
    rwa [heq] at hpos
  have hcrossA_sign : ∀ i : Fin m, 0 < (-1 : ℝ) ^ i.1 * crossA a b i := fun i =>
    sign_prod_interlacing_lt (fun j => b j - a i) i.1
      (fun j hj => by linarith [hba_lt i j hj])
      (fun j hj => by linarith [hab_le i j hj])
      (by omega)
  have hcrossB_sign : ∀ j : Fin m, 0 < (-1 : ℝ) ^ (m - 1 - j.1) * crossB a b j := fun j => by
    rw [crossB_eq]
    have hsplit : ∏ i : Fin m, (b j - a i) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin m => j.1 < i.1), (b j - a i)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬(j.1 < i.1)), (b j - a i)) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ _ _).symm
    rw [hsplit]
    have hcard : (Finset.univ.filter (fun i : Fin m => j.1 < i.1)).card = m - 1 - j.1 := by
      have heq : Finset.univ.filter (fun i : Fin m => j.1 < i.1) =
          Finset.univ.image (fun t : Fin (m - 1 - j.1) =>
            (⟨j.1 + 1 + t.1, by omega⟩ : Fin m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hi => ⟨⟨i.1 - (j.1 + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩,
          by rintro ⟨t, rfl⟩; dsimp; omega⟩
      rw [heq, Finset.card_image_of_injective _ (fun x y hxy =>
        Fin.ext (by have := congr_arg Fin.val hxy; dsimp at this; omega)),
        Finset.card_univ, Fintype.card_fin]
    have h1 : 0 < (-1 : ℝ) ^ (m - 1 - j.1) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin m => j.1 < i.1), (b j - a i) := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_pos (fun i hi => by
        have := hba_lt i j (Finset.mem_filter.mp hi).2; linarith)
    have h2 : 0 < ∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬(j.1 < i.1)), (b j - a i) :=
      Finset.prod_pos (fun i hi => by
        have := hab_le i j (by have := (Finset.mem_filter.mp hi).2; omega); linarith)
    rw [← mul_assoc]; exact mul_pos h1 h2
  have hprodB_sign : ∀ j : Fin m, 0 < (-1 : ℝ) ^ (m - 1 - j.1) * prodB b j := fun j => by
    rw [prodB_eq]
    have hsplit : ∏ l ∈ Finset.univ.erase j, (b j - b l) =
        (∏ l ∈ (Finset.univ.erase j).filter (fun l : Fin m => j.1 < l.1), (b j - b l)) *
        (∏ l ∈ (Finset.univ.erase j).filter (fun l : Fin m => ¬(j.1 < l.1)), (b j - b l)) :=
      (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    rw [hsplit]
    have hfilt : (Finset.univ.erase j).filter (fun l : Fin m => j.1 < l.1) =
        Finset.univ.filter (fun l : Fin m => j.1 < l.1) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h => h.2, fun h => ⟨fun heq => by rw [heq] at h; omega, h⟩⟩
    have hcard : ((Finset.univ.erase j).filter (fun l : Fin m => j.1 < l.1)).card =
        m - 1 - j.1 := by
      rw [hfilt]
      have heq : Finset.univ.filter (fun l : Fin m => j.1 < l.1) =
          Finset.univ.image (fun t : Fin (m - 1 - j.1) =>
            (⟨j.1 + 1 + t.1, by omega⟩ : Fin m)) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hl => ⟨⟨l.1 - (j.1 + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩,
          by rintro ⟨t, rfl⟩; dsimp; omega⟩
      rw [heq, Finset.card_image_of_injective _ (fun x y hxy =>
        Fin.ext (by have := congr_arg Fin.val hxy; dsimp at this; omega)),
        Finset.card_univ, Fintype.card_fin]
    have h1 : 0 < (-1 : ℝ) ^ (m - 1 - j.1) *
        ∏ l ∈ (Finset.univ.erase j).filter (fun l : Fin m => j.1 < l.1), (b j - b l) := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_pos (fun l hl => by
        have := hb (show j < l from (Finset.mem_filter.mp hl).2); linarith)
    have h2 : 0 < ∏ l ∈ (Finset.univ.erase j).filter (fun l : Fin m => ¬(j.1 < l.1)),
        (b j - b l) :=
      Finset.prod_pos (fun l hl => by
        have hmem := Finset.mem_filter.mp hl
        have hne : l ≠ j := (Finset.mem_erase.mp hmem.1).1
        have hlt : l < j := by
          change l.1 < j.1
          have : l.1 ≠ j.1 := fun h => hne (Fin.ext h)
          have := hmem.2; omega
        linarith [hb hlt])
    rw [← mul_assoc]; exact mul_pos h1 h2
  have hPA_CA_pos : ∀ i : Fin m, 0 < prodA a i * crossA a b i := fun i => by
    have h := mul_pos (hprodA_sign i) (hcrossA_sign i)
    have hsq : ((-1 : ℝ) ^ i.1) * ((-1 : ℝ) ^ i.1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    nlinarith
  have hCB_PB_pos : ∀ j : Fin m, 0 < crossB a b j * prodB b j := fun j => by
    have h := mul_pos (hcrossB_sign j) (hprodB_sign j)
    have hsq : ((-1 : ℝ) ^ (m - 1 - j.1)) * ((-1 : ℝ) ^ (m - 1 - j.1)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    nlinarith
  let r : Fin m → ℝ := fun i => crossA a b i / prodA a i
  let s : Fin m → ℝ := fun j => crossB a b j / prodB b j
  have hr_pos : ∀ i, 0 < r i := fun i => by
    dsimp only [r]
    have hne : prodA a i ≠ 0 := prodA_ne_zero ha i
    have hmul : 0 < prodA a i * crossA a b i := hPA_CA_pos i
    have hsq : 0 < prodA a i ^ 2 := sq_pos_of_ne_zero hne
    have : crossA a b i / prodA a i = (prodA a i * crossA a b i) / (prodA a i ^ 2) := by
      field_simp [hne]
    rw [this]; exact div_pos hmul hsq
  have hs_pos : ∀ j, 0 < s j := fun j => by
    dsimp only [s]
    have hne : prodB b j ≠ 0 := prodB_ne_zero hb j
    have hmul : 0 < crossB a b j * prodB b j := hCB_PB_pos j
    have hsq : 0 < prodB b j ^ 2 := sq_pos_of_ne_zero hne
    have : crossB a b j / prodB b j = (crossB a b j * prodB b j) / (prodB b j ^ 2) := by
      field_simp [hne]
    rw [this]; exact div_pos hmul hsq
  have hp_nn : ∀ i, 0 ≤ p i := fun i => div_nonneg (sq_nonneg _) (hPA_CA_pos i).le
  have hq_nn : ∀ j, 0 ≤ q j := fun j => div_nonneg (sq_nonneg _) (hCB_PB_pos j).le
  have hba_ne : ∀ i j, b j - a i ≠ 0 := fun i j => by
    by_cases h : i.1 ≤ j.1
    · linarith [hab_le i j h]
    · linarith [hba_lt i j (by omega)]
  -- Lagrange Identity 1: `∑ j, s j / (b j - a i) = 1`
  let FA : Polynomial ℝ := ∏ i : Fin m, (X - C (a i))
  let FB : Polynomial ℝ := ∏ j : Fin m, (X - C (b j))
  have hFA_eval : ∀ x : ℝ, FA.eval x = ∏ i : Fin m, (x - a i) := fun x => by
    dsimp only [FA]; rw [← coe_evalRingHom, map_prod]
    exact Finset.prod_congr rfl (fun i _ => by simp [coe_evalRingHom])
  have hFB_eval : ∀ x : ℝ, FB.eval x = ∏ j : Fin m, (x - b j) := fun x => by
    dsimp only [FB]; rw [← coe_evalRingHom, map_prod]
    exact Finset.prod_congr rfl (fun j _ => by simp [coe_evalRingHom])
  have hFB_ai_eq : ∀ i : Fin m, FB.eval (a i) = (-1 : ℝ) ^ m * crossA a b i := fun i => by
    rw [hFB_eval]; rw [crossA_eq]
    have h1 : ∀ j : Fin m, a i - b j = (-1 : ℝ) * (b j - a i) := fun j => by ring
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hFB_ai_ne : ∀ i : Fin m, FB.eval (a i) ≠ 0 := fun i => by
    rw [hFB_eval]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => fun h => hba_ne i j (by linarith))
  have hFB_erase_eval : ∀ (i j : Fin m),
      (∏ l ∈ (Finset.univ : Finset (Fin m)).erase j, (X - C (b l))).eval (a i) =
        -FB.eval (a i) / (b j - a i) := fun i j => by
    rw [← coe_evalRingHom, map_prod]
    have hmul : (a i - b j) * ∏ l ∈ (Finset.univ : Finset (Fin m)).erase j,
        (evalRingHom (a i)) (X - C (b l)) = FB.eval (a i) := by
      rw [hFB_eval, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1; exact Finset.prod_congr rfl (fun l _ => by simp [coe_evalRingHom])
    have hne : b j - a i ≠ 0 := hba_ne i j
    simp only [coe_evalRingHom] at hmul ⊢
    field_simp [hne]; linarith
  have hsum_s : ∀ i : Fin m, ∑ j : Fin m, s j / (b j - a i) = 1 := fun i => by
    have hdiff_deg : (FA - FB).natDegree < m := by
      refine natDegree_lt_of_coeff_ge (by omega) ?_ ?_
      · refine le_trans (natDegree_sub_le FA FB) (max_le ?_ ?_)
        · rw [prod_X_sub_C_natDegree, Finset.card_univ, Fintype.card_fin]
        · rw [prod_X_sub_C_natDegree, Finset.card_univ, Fintype.card_fin]
      · rw [coeff_sub]
        have h1 : FA.coeff m = 1 := by
          have hd : FA.natDegree = m := by
            rw [prod_X_sub_C_natDegree, Finset.card_univ, Fintype.card_fin]
          rw [← hd]; exact (prod_X_sub_C_monic _ _).leadingCoeff
        have h2 : FB.coeff m = 1 := by
          have hd : FB.natDegree = m := by
            rw [prod_X_sub_C_natDegree, Finset.card_univ, Fintype.card_fin]
          rw [← hd]; exact (prod_X_sub_C_monic _ _).leadingCoeff
        rw [h1, h2, sub_self]
    have hlag := lagrange_eval_pos hb hdiff_deg
    have heval := congr_arg (fun P : Polynomial ℝ => P.eval (a i)) hlag
    rw [eval_sub, hFA_eval, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), zero_sub] at heval
    rw [← coe_evalRingHom, map_sum] at heval
    have hterm : ∀ j : Fin m, (evalRingHom (a i)) (C ((FA - FB).eval (b j) / prodB b j) *
        ∏ l ∈ (Finset.univ : Finset (Fin m)).erase j, (X - C (b l))) =
        (-FB.eval (a i)) * (s j / (b j - a i)) := fun j => by
      rw [map_mul, coe_evalRingHom, eval_C, eval_sub, hFA_eval, hFB_eval,
        Finset.prod_eq_zero (f := fun l => b j - b l) (Finset.mem_univ j) (sub_self (b j)),
        sub_zero, hFB_erase_eval i j]
      dsimp only [s, crossB_eq]; ring
    simp_rw [hterm, ← Finset.mul_sum] at heval
    have hne : -FB.eval (a i) ≠ 0 := neg_ne_zero.mpr (hFB_ai_ne i)
    exact mul_left_cancel₀ hne (by rw [mul_one]; exact heval.symm)
  -- Off-diagonal orthogonality: `∑ j, s j / ((b j - a i₁) * (b j - a i₂)) = 0` for `i₁ ≠ i₂`
  have hoff : ∀ {i₁ i₂ : Fin m}, i₁ ≠ i₂ →
      ∑ j : Fin m, s j / ((b j - a i₁) * (b j - a i₂)) = 0 := fun {i₁ i₂} hne => by
    have hdiff : a i₁ - a i₂ ≠ 0 := sub_ne_zero.mpr (fun h => hne (ha.injective h))
    have hmul : (a i₁ - a i₂) * ∑ j : Fin m, s j / ((b j - a i₁) * (b j - a i₂)) = 0 := by
      rw [Finset.mul_sum]
      have hterm : ∀ j : Fin m,
          (a i₁ - a i₂) * (s j / ((b j - a i₁) * (b j - a i₂))) =
            s j / (b j - a i₁) - s j / (b j - a i₂) := fun j => by
        have h1 := hba_ne i₁ j; have h2 := hba_ne i₂ j
        field_simp [h1, h2]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, hsum_s i₁, hsum_s i₂, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hdiff
  -- Diagonal orthogonality: `r i * ∑ j, s j / (b j - a i)^2 = 1`
  have hdiag : ∀ i : Fin m, r i * ∑ j : Fin m, s j / (b j - a i) ^ 2 = 1 := fun i => by
    let GA : Polynomial ℝ := ∏ l ∈ (Finset.univ : Finset (Fin m)).erase i, (X - C (a l))
    have hGA_deg : GA.natDegree < m := by
      rw [prod_X_sub_C_natDegree, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]; omega
    have hGA_eval : ∀ x : ℝ, GA.eval x =
        ∏ l ∈ (Finset.univ : Finset (Fin m)).erase i, (x - a l) := fun x => by
      dsimp only [GA]; rw [← coe_evalRingHom, map_prod]
      exact Finset.prod_congr rfl (fun l _ => by simp [coe_evalRingHom])
    have hlag := lagrange_eval_pos hb hGA_deg
    have heval := congr_arg (fun P : Polynomial ℝ => P.eval (a i)) hlag
    rw [hGA_eval, ← coe_evalRingHom, map_sum] at heval
    have hLHS : ∏ l ∈ (Finset.univ : Finset (Fin m)).erase i, (a i - a l) =
        (-1 : ℝ) ^ (m - 1) * prodA a i := prodB_eq_neg_pow_prodA a i
    rw [hLHS] at heval
    have hGA_bj : ∀ j : Fin m, GA.eval (b j) = crossB a b j / (b j - a i) := fun j => by
      rw [hGA_eval]; rw [crossB_eq]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      exact (mul_div_cancel_left₀ _ (hba_ne i j)).symm
    have hterm : ∀ j : Fin m, (evalRingHom (a i)) (C (GA.eval (b j) / prodB b j) *
        ∏ l ∈ (Finset.univ : Finset (Fin m)).erase j, (X - C (b l))) =
        (-FB.eval (a i)) * (s j / (b j - a i) ^ 2) := fun j => by
      rw [map_mul, coe_evalRingHom, eval_C, hGA_bj j, hFB_erase_eval i j]
      dsimp only [s]; have h1 := hba_ne i j; have h2 := prodB_ne_zero hb j
      field_simp [h1, h2]
    simp_rw [hterm, ← Finset.mul_sum] at heval
    have hpow1 : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      conv_lhs => rw [hm_eq, pow_succ]
      ring
    have hpow : -FB.eval (a i) = (-1 : ℝ) ^ (m - 1) * crossA a b i := by
      rw [hFB_ai_eq i, hpow1]; ring
    rw [hpow] at heval
    have hsign_ne : (-1 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    have hPA_eq : prodA a i = crossA a b i * ∑ j : Fin m, s j / (b j - a i) ^ 2 := by
      have := mul_left_cancel₀ hsign_ne (by linarith :
        (-1 : ℝ) ^ (m - 1) * prodA a i =
          (-1 : ℝ) ^ (m - 1) * (crossA a b i * ∑ j : Fin m, s j / (b j - a i) ^ 2))
      exact this
    dsimp only [r]
    have hne : prodA a i ≠ 0 := prodA_ne_zero ha i
    rw [div_mul_eq_mul_div, ← hPA_eq, div_self hne]
  -- Define signs and `U`
  let α : Fin m → ℝ := fun i => poly.eval (-a i) / prodA a i
  let β : Fin m → ℝ := fun j => (-1 : ℝ) ^ (m - 1) * poly.eval (-b j) / crossB a b j
  let sigA : Fin m → ℝ := fun i => if α i < 0 then -1 else 1
  let sigB : Fin m → ℝ := fun j => if β j < 0 then -1 else 1
  have hsigA_sq : ∀ i, sigA i ^ 2 = 1 := fun i => by dsimp only [sigA]; split_ifs <;> norm_num
  have hsigB_sq : ∀ j, sigB j ^ 2 = 1 := fun j => by dsimp only [sigB]; split_ifs <;> norm_num
  let U : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j i =>
    sigB j * sigA i * Real.sqrt (s j * r i) / (b j - a i)
  have hUTU : Uᵀ * U = 1 := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    have hterm : ∀ j : Fin m,
        (sigB j * sigA i₁ * Real.sqrt (s j * r i₁) / (b j - a i₁)) *
        (sigB j * sigA i₂ * Real.sqrt (s j * r i₂) / (b j - a i₂)) =
        (sigA i₁ * sigA i₂ * Real.sqrt (r i₁) * Real.sqrt (r i₂)) *
          (s j / ((b j - a i₁) * (b j - a i₂))) := fun j => by
      rw [Real.sqrt_mul (hs_pos j).le, Real.sqrt_mul (hs_pos j).le]
      have hssq : Real.sqrt (s j) ^ 2 = s j := Real.sq_sqrt (hs_pos j).le
      have h1 := hba_ne i₁ j; have h2 := hba_ne i₂ j; have hbs := hsigB_sq j
      field_simp [h1, h2]
      rw [hbs, hssq]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    by_cases h12 : i₁ = i₂
    · subst h12
      simp only [ite_true]
      have hsq_r : Real.sqrt (r i₁) * Real.sqrt (r i₁) = r i₁ := Real.mul_self_sqrt (hr_pos i₁).le
      have hsq_a : sigA i₁ * sigA i₁ = 1 := by have := hsigA_sq i₁; linarith
      have hsum_eq : ∑ j : Fin m, s j / ((b j - a i₁) * (b j - a i₁)) =
          ∑ j : Fin m, s j / (b j - a i₁) ^ 2 :=
        Finset.sum_congr rfl (fun j _ => by ring)
      rw [hsum_eq]
      calc sigA i₁ * sigA i₁ * Real.sqrt (r i₁) * Real.sqrt (r i₁) *
              ∑ j : Fin m, s j / (b j - a i₁) ^ 2
          = (sigA i₁ * sigA i₁) * (Real.sqrt (r i₁) * Real.sqrt (r i₁)) *
              ∑ j : Fin m, s j / (b j - a i₁) ^ 2 := by ring
        _ = r i₁ * ∑ j : Fin m, s j / (b j - a i₁) ^ 2 := by rw [hsq_a, hsq_r, one_mul]
        _ = 1 := hdiag i₁
    · simp only [h12, ite_false, hoff h12, mul_zero]
  have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.mp hUTU
  -- State mapping: `U *ᵥ √p = √q`
  have hstate : ∀ j : Fin m, ∑ i : Fin m, U j i * Real.sqrt (p i) = Real.sqrt (q j) := fun j => by
    have hα_eq : ∀ i : Fin m, sigA i * Real.sqrt (r i) * Real.sqrt (p i) = α i := fun i => by
      have hsq : (Real.sqrt (r i) * Real.sqrt (p i)) ^ 2 = α i ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hr_pos i).le, Real.sq_sqrt (hp_nn i)]
        dsimp only [r, p, α]
        have h1 : prodA a i ≠ 0 := prodA_ne_zero ha i
        have h2 : crossA a b i ≠ 0 := fun h => by
          have := hPA_CA_pos i; rw [h, mul_zero] at this; linarith
        field_simp [h1, h2]
      have habs : Real.sqrt (r i) * Real.sqrt (p i) = |α i| := by
        have hnn : 0 ≤ Real.sqrt (r i) * Real.sqrt (p i) := by positivity
        rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_sq_eq_abs]
      rw [mul_assoc, habs]
      dsimp only [sigA]
      split_ifs with hlt
      · rw [abs_of_neg hlt]; ring
      · rw [abs_of_nonneg (not_lt.mp hlt)]; ring
    have hβ_eq : sigB j * Real.sqrt (s j) * β j = Real.sqrt (q j) := by
      have hsq : (Real.sqrt (s j) * |β j|) ^ 2 = q j := by
        rw [mul_pow, Real.sq_sqrt (hs_pos j).le, sq_abs]
        dsimp only [s, β, q]
        have h1 : prodB b j ≠ 0 := prodB_ne_zero hb j
        have h2 : crossB a b j ≠ 0 := fun h => by
          have := hCB_PB_pos j; rw [h, zero_mul] at this; linarith
        have hp2 : ((-1 : ℝ) ^ (m - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        field_simp [h1, h2]
        rw [hp2, one_mul]
      have habs : sigB j * β j = |β j| := by
        dsimp only [sigB]
        split_ifs with hlt
        · rw [abs_of_neg hlt]; ring
        · rw [abs_of_nonneg (not_lt.mp hlt)]; ring
      have hnn : 0 ≤ Real.sqrt (s j) * |β j| := by positivity
      calc sigB j * Real.sqrt (s j) * β j
          = Real.sqrt (s j) * (sigB j * β j) := by ring
        _ = Real.sqrt (s j) * |β j| := by rw [habs]
        _ = Real.sqrt ((Real.sqrt (s j) * |β j|) ^ 2) := (Real.sqrt_sq hnn).symm
        _ = Real.sqrt (q j) := by rw [hsq]
    have hlag := lagrange_eval_neg ha (by omega : poly.natDegree < m)
    have heval := congr_arg (fun P : Polynomial ℝ => P.eval (-b j)) hlag
    rw [← coe_evalRingHom, map_sum] at heval
    have hterm_lag : ∀ i : Fin m, (evalRingHom (-b j)) (C (poly.eval (-a i) / gridDenom a i) *
        ∏ l ∈ (Finset.univ : Finset (Fin m)).erase i, (X + C (a l))) =
        ((-1 : ℝ) ^ (m - 1) * crossB a b j) * (α i / (b j - a i)) := fun i => by
      rw [map_mul, map_prod]
      have hprod : ∏ l ∈ (Finset.univ : Finset (Fin m)).erase i,
          (evalRingHom (-b j)) (X + C (a l)) =
          (-1 : ℝ) ^ (m - 1) * (crossB a b j / (b j - a i)) := by
        have h1 : ∀ l ∈ (Finset.univ : Finset (Fin m)).erase i,
            (evalRingHom (-b j)) (X + C (a l)) = (-1 : ℝ) * (b j - a l) := fun l _ => by
          simp [coe_evalRingHom]; ring
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        congr 1; rw [crossB_eq]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        exact (mul_div_cancel_left₀ _ (hba_ne i j)).symm
      rw [hprod]
      simp only [coe_evalRingHom, eval_C]
      change (poly.eval (-a i) / prodA a i) * _ = _
      dsimp only [α]; ring
    simp_rw [hterm_lag, ← Finset.mul_sum] at heval
    rw [coe_evalRingHom] at heval
    have hsum_α : ∑ i : Fin m, α i / (b j - a i) = β j := by
      have hcb_ne : crossB a b j ≠ 0 := fun h => by
        have := hCB_PB_pos j; rw [h, zero_mul] at this; linarith
      have hp2 : ((-1 : ℝ) ^ (m - 1)) * ((-1 : ℝ) ^ (m - 1)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      dsimp only [β]
      field_simp [hcb_ne]
      calc (∑ i : Fin m, α i / (b j - a i)) * crossB a b j
          = (-1 : ℝ) ^ (m - 1) * (((-1 : ℝ) ^ (m - 1) * crossB a b j) *
              ∑ i : Fin m, α i / (b j - a i)) := by
              calc _ = (((-1 : ℝ) ^ (m - 1)) * ((-1 : ℝ) ^ (m - 1))) *
                      (crossB a b j * ∑ i : Fin m, α i / (b j - a i)) := by rw [hp2]; ring
                _ = _ := by ring
        _ = (-1 : ℝ) ^ (m - 1) * poly.eval (-b j) := by rw [← heval]
    have hUterm : ∀ i : Fin m, U j i * Real.sqrt (p i) =
        (sigB j * Real.sqrt (s j)) * (α i / (b j - a i)) := fun i => by
      simp only [U, Matrix.of_apply, Real.sqrt_mul (hs_pos j).le]
      rw [← hα_eq i]; ring
    simp_rw [hUterm, ← Finset.mul_sum, hsum_α]
    exact hβ_eq
  -- PSD rank-1 identity: `(Uᵀ diag(b) U - diag(a))_{i₁, i₂} = u_{i₁} u_{i₂}`
  let u : Fin m → ℝ := fun i => sigA i * Real.sqrt (r i)
  refine ⟨U, hUTU, hUUT, hp_nn, hq_nn, hstate, u, fun i₁ i₂ => ?_⟩
  have hterm : ∀ j : Fin m, U j i₁ * b j * U j i₂ =
      u i₁ * u i₂ * (s j / (b j - a i₂)) +
      a i₁ * (U j i₁ * U j i₂) := fun j => by
    simp only [U, Matrix.of_apply, u, Real.sqrt_mul (hs_pos j).le]
    have hssq : Real.sqrt (s j) ^ 2 = s j := Real.sq_sqrt (hs_pos j).le
    have h1 := hba_ne i₁ j; have h2 := hba_ne i₂ j; have hbs := hsigB_sq j
    field_simp [h1, h2]
    rw [hbs, hssq]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdot : ∑ j : Fin m, U j i₁ * U j i₂ = if i₁ = i₂ then 1 else 0 := by
    have := congr_fun (congr_fun hUTU i₁) i₂
    simpa [Matrix.mul_apply, transpose_apply, Matrix.one_apply] using this
  rw [hsum_s i₂, mul_one, hdot]
  split_ifs <;> ring

/-! ### Part 3: Exact Real-Orthogonal Matrix for Case 2 (`(n + 1) × (n + 1)`) -/

public lemma case2_strictMono {n : ℕ} {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ}
    (hab : ∀ j : Fin n, a j.castSucc < b j)
    (hba : ∀ j : Fin n, b j < a j.succ) :
    StrictMono a ∧ StrictMono b ∧
    (∀ (i : Fin (n + 1)) (j : Fin n), i.1 ≤ j.1 → a i < b j) ∧
    (∀ (i : Fin (n + 1)) (j : Fin n), j.1 < i.1 → b j < a i) := by
  have ha_step : ∀ j : Fin n, a j.castSucc < a j.succ := fun j => lt_trans (hab j) (hba j)
  have ha_mono : StrictMono a := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    induction d generalizing i j with
    | zero =>
      let idx : Fin n := ⟨i.1, by omega⟩
      have hi : i = idx.castSucc := Fin.ext rfl
      have hj : j = idx.succ := Fin.ext (by dsimp only [idx, Fin.succ]; omega)
      rw [hi, hj]; exact ha_step idx
    | succ d ih =>
      let idx : Fin n := ⟨i.1, by omega⟩
      have hi : i = idx.castSucc := Fin.ext rfl
      rw [hi]
      exact lt_trans (ha_step idx) (@ih idx.succ j
        (by simp only [Fin.lt_def, Fin.val_succ, idx]; omega)
        (by simp only [Fin.val_succ, idx]; omega))
  have hb_mono : StrictMono b := fun j₁ j₂ hj =>
    lt_trans (hba j₁)
      (lt_of_le_of_lt (ha_mono.monotone (show j₁.succ ≤ j₂.castSucc from hj)) (hab j₂))
  refine ⟨ha_mono, hb_mono, ?_, ?_⟩
  · intro i j hij
    exact lt_of_le_of_lt (ha_mono.monotone (show i ≤ j.castSucc from hij)) (hab j)
  · intro i j hji
    exact lt_of_lt_of_le (hba j) (ha_mono.monotone (show j.succ ≤ i from hji))

/-- Exact `(n + 1) × (n + 1)` real orthogonal matrix `U` for a Case 2 interlacing move
(`a_0 < b_0 < ... < b_{n-1} < a_n`):
- `Uᵀ * U = 1`, `U * Uᵀ = 1`,
- `U *ᵥ √p = (√q, 0)` (last entry vanishes),
- For every `δ > 0` and `M_big ≥ δ + |c| + B / δ`,
  `(Uᵀ * diag(b + δ, M_big) * U - diag(a))` is PSD on `ℂ`. -/
public theorem case2_orth_matrix {n : ℕ} (hn : 1 ≤ n) {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ}
    (hab : ∀ j : Fin n, a j.castSucc < b j) (hba : ∀ j : Fin n, b j < a j.succ)
    (poly : Polynomial ℝ) (hdeg : poly.natDegree ≤ n - 1) :
    let p : Fin (n + 1) → ℝ := fun i => (poly.eval (-a i)) ^ 2 / (prodA a i * crossA a b i)
    let q : Fin n → ℝ := fun j => (poly.eval (-b j)) ^ 2 / (-(crossB a b j * prodB b j))
    let c : ℝ := (∑ i : Fin (n + 1), a i) - ∑ j : Fin n, b j
    let B : ℝ := ∑ i : Fin (n + 1), (crossA a b i / prodA a i) * (a i) ^ 2
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      (∀ i, 0 ≤ p i) ∧ (∀ j, 0 ≤ q j) ∧
      (∀ j : Fin n, ∑ i : Fin (n + 1), U j.castSucc i * Real.sqrt (p i) = Real.sqrt (q j)) ∧
      (∑ i : Fin (n + 1), U (Fin.last n) i * Real.sqrt (p i) = 0) ∧
      ∀ {δ M_big : ℝ}, 0 < δ → δ + |c| + B / δ ≤ M_big →
        let Db : Fin (n + 1) → ℝ := fun k =>
          if h : k.1 < n then b ⟨k.1, h⟩ + δ else M_big
        ((U.map Complex.ofReal)ᴴ * Matrix.diagonal (fun k => (Db k : ℂ)) *
          (U.map Complex.ofReal) - Matrix.diagonal (fun i => (a i : ℂ))).PosSemidef := by
  intro p q c B
  obtain ⟨ha, hb, hab_le, hba_lt⟩ := case2_strictMono hab hba
  -- Signs of `prodA, crossA, crossB, prodB`
  have hprodA_sign : ∀ i : Fin (n + 1), 0 < (-1 : ℝ) ^ i.1 * prodA a i := fun i => by
    rw [prodA_eq]
    have hpos := sign_prod_interlacing_lt (fun l : Fin (n + 1) => if l = i then 1 else a l - a i)
      i.1
      (fun l hl => by
        have hne : l ≠ i := fun h => by rw [h] at hl; omega
        simp only [hne, ite_false]; linarith [ha (show l < i from hl)])
      (fun l hl => by
        by_cases hli : l = i
        · simp [hli]
        · simp only [hli, ite_false]; linarith [ha (show i < l by
            change i.1 < l.1; have : i.1 ≠ l.1 := fun h => hli (Fin.ext h.symm); omega)])
      (by omega)
    have heq : ∏ l : Fin (n + 1), (if l = i then 1 else a l - a i) =
        ∏ l ∈ Finset.univ.erase i, (a l - a i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [ite_true, one_mul]
      exact Finset.prod_congr rfl (fun l hl => by simp [(Finset.mem_erase.mp hl).1])
    rwa [heq] at hpos
  have hcrossA_sign : ∀ i : Fin (n + 1), 0 < (-1 : ℝ) ^ i.1 * crossA a b i := fun i =>
    sign_prod_interlacing_lt (fun j : Fin n => b j - a i) i.1
      (fun j hj => by linarith [hba_lt i j hj])
      (fun j hj => by linarith [hab_le i j hj])
      (by omega)
  have hcrossB_sign : ∀ j : Fin n, 0 < (-1 : ℝ) ^ (n - j.1) * crossB a b j := fun j => by
    rw [crossB_eq]
    have hsplit : ∏ i : Fin (n + 1), (b j - a i) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => j.1 < i.1), (b j - a i)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬(j.1 < i.1)), (b j - a i)) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ _ _).symm
    rw [hsplit]
    have hcard : (Finset.univ.filter (fun i : Fin (n + 1) => j.1 < i.1)).card = n - j.1 := by
      have heq : Finset.univ.filter (fun i : Fin (n + 1) => j.1 < i.1) =
          Finset.univ.image (fun t : Fin (n - j.1) =>
            (⟨j.1 + 1 + t.1, by omega⟩ : Fin (n + 1))) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hi => ⟨⟨i.1 - (j.1 + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩,
          by rintro ⟨t, rfl⟩; dsimp; omega⟩
      rw [heq, Finset.card_image_of_injective _ (fun x y hxy =>
        Fin.ext (by have := congr_arg Fin.val hxy; dsimp at this; omega)),
        Finset.card_univ, Fintype.card_fin]
    have h1 : 0 < (-1 : ℝ) ^ (n - j.1) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => j.1 < i.1), (b j - a i) := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_pos (fun i hi => by
        have := hba_lt i j (Finset.mem_filter.mp hi).2; linarith)
    have h2 : 0 < ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬(j.1 < i.1)), (b j - a i) :=
      Finset.prod_pos (fun i hi => by
        have := hab_le i j (by have := (Finset.mem_filter.mp hi).2; omega); linarith)
    rw [← mul_assoc]; exact mul_pos h1 h2
  have hprodB_sign : ∀ j : Fin n, 0 < (-1 : ℝ) ^ (n - 1 - j.1) * prodB b j := fun j => by
    rw [prodB_eq]
    have hsplit : ∏ l ∈ Finset.univ.erase j, (b j - b l) =
        (∏ l ∈ (Finset.univ.erase j).filter (fun l : Fin n => j.1 < l.1), (b j - b l)) *
        (∏ l ∈ (Finset.univ.erase j).filter (fun l : Fin n => ¬(j.1 < l.1)), (b j - b l)) :=
      (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    rw [hsplit]
    have hfilt : (Finset.univ.erase j).filter (fun l : Fin n => j.1 < l.1) =
        Finset.univ.filter (fun l : Fin n => j.1 < l.1) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h => h.2, fun h => ⟨fun heq => by rw [heq] at h; omega, h⟩⟩
    have hcard : ((Finset.univ.erase j).filter (fun l : Fin n => j.1 < l.1)).card =
        n - 1 - j.1 := by
      rw [hfilt]
      have heq : Finset.univ.filter (fun l : Fin n => j.1 < l.1) =
          Finset.univ.image (fun t : Fin (n - 1 - j.1) =>
            (⟨j.1 + 1 + t.1, by omega⟩ : Fin n)) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hl => ⟨⟨l.1 - (j.1 + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩,
          by rintro ⟨t, rfl⟩; dsimp; omega⟩
      rw [heq, Finset.card_image_of_injective _ (fun x y hxy =>
        Fin.ext (by have := congr_arg Fin.val hxy; dsimp at this; omega)),
        Finset.card_univ, Fintype.card_fin]
    have h1 : 0 < (-1 : ℝ) ^ (n - 1 - j.1) *
        ∏ l ∈ (Finset.univ.erase j).filter (fun l : Fin n => j.1 < l.1), (b j - b l) := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_pos (fun l hl => by
        have := hb (show j < l from (Finset.mem_filter.mp hl).2); linarith)
    have h2 : 0 < ∏ l ∈ (Finset.univ.erase j).filter (fun l : Fin n => ¬(j.1 < l.1)),
        (b j - b l) :=
      Finset.prod_pos (fun l hl => by
        have hmem := Finset.mem_filter.mp hl
        have hne : l ≠ j := (Finset.mem_erase.mp hmem.1).1
        have hlt : l < j := by
          change l.1 < j.1
          have : l.1 ≠ j.1 := fun h => hne (Fin.ext h)
          have := hmem.2; omega
        linarith [hb hlt])
    rw [← mul_assoc]; exact mul_pos h1 h2
  have hPA_CA_pos : ∀ i : Fin (n + 1), 0 < prodA a i * crossA a b i := fun i => by
    have h := mul_pos (hprodA_sign i) (hcrossA_sign i)
    have hsq : ((-1 : ℝ) ^ i.1) * ((-1 : ℝ) ^ i.1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    nlinarith
  have hCB_PB_neg : ∀ j : Fin n, 0 < -(crossB a b j * prodB b j) := fun j => by
    have h := mul_pos (hcrossB_sign j) (hprodB_sign j)
    have hpow : n - j.1 = (n - 1 - j.1) + 1 := by omega
    rw [hpow, pow_succ] at h
    have hsq : ((-1 : ℝ) ^ (n - 1 - j.1)) * ((-1 : ℝ) ^ (n - 1 - j.1)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    nlinarith
  let r : Fin (n + 1) → ℝ := fun i => crossA a b i / prodA a i
  let s : Fin n → ℝ := fun j => -crossB a b j / prodB b j
  have hr_pos : ∀ i, 0 < r i := fun i => by
    dsimp only [r]
    have hne : prodA a i ≠ 0 := prodA_ne_zero ha i
    have : crossA a b i / prodA a i = (prodA a i * crossA a b i) / (prodA a i ^ 2) := by
      field_simp [hne]
    rw [this]; exact div_pos (hPA_CA_pos i) (sq_pos_of_ne_zero hne)
  have hs_pos : ∀ j, 0 < s j := fun j => by
    dsimp only [s]
    have hne : prodB b j ≠ 0 := prodB_ne_zero hb j
    have : -crossB a b j / prodB b j = (-(crossB a b j * prodB b j)) / (prodB b j ^ 2) := by
      field_simp [hne]
    rw [this]; exact div_pos (hCB_PB_neg j) (sq_pos_of_ne_zero hne)
  have hp_nn : ∀ i, 0 ≤ p i := fun i => div_nonneg (sq_nonneg _) (hPA_CA_pos i).le
  have hq_nn : ∀ j, 0 ≤ q j := fun j => div_nonneg (sq_nonneg _) (hCB_PB_neg j).le
  have hba_ne : ∀ (i : Fin (n + 1)) (j : Fin n), b j - a i ≠ 0 := fun i j => by
    by_cases h : i.1 ≤ j.1
    · linarith [hab_le i j h]
    · linarith [hba_lt i j (by omega)]
  let FA : Polynomial ℝ := ∏ i : Fin (n + 1), (X - C (a i))
  let FB : Polynomial ℝ := ∏ j : Fin n, (X - C (b j))
  have hFA_eval : ∀ x : ℝ, FA.eval x = ∏ i : Fin (n + 1), (x - a i) := fun x => by
    dsimp only [FA]; rw [← coe_evalRingHom, map_prod]
    exact Finset.prod_congr rfl (fun i _ => by simp [coe_evalRingHom])
  have hFB_eval : ∀ x : ℝ, FB.eval x = ∏ j : Fin n, (x - b j) := fun x => by
    dsimp only [FB]; rw [← coe_evalRingHom, map_prod]
    exact Finset.prod_congr rfl (fun j _ => by simp [coe_evalRingHom])
  have hFB_ai_eq : ∀ i : Fin (n + 1), FB.eval (a i) = (-1 : ℝ) ^ n * crossA a b i := fun i => by
    rw [hFB_eval]; rw [crossA_eq]
    have h1 : ∀ j : Fin n, a i - b j = (-1 : ℝ) * (b j - a i) := fun j => by ring
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hFB_ai_ne : ∀ i : Fin (n + 1), FB.eval (a i) ≠ 0 := fun i => by
    rw [hFB_eval]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => fun h => hba_ne i j (by linarith))
  have hFB_erase_eval : ∀ (i : Fin (n + 1)) (j : Fin n),
      (∏ l ∈ (Finset.univ : Finset (Fin n)).erase j, (X - C (b l))).eval (a i) =
        -FB.eval (a i) / (b j - a i) := fun i j => by
    rw [← coe_evalRingHom, map_prod]
    have hmul : (a i - b j) * ∏ l ∈ (Finset.univ : Finset (Fin n)).erase j,
        (evalRingHom (a i)) (X - C (b l)) = FB.eval (a i) := by
      rw [hFB_eval, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1; exact Finset.prod_congr rfl (fun l _ => by simp [coe_evalRingHom])
    have hne : b j - a i ≠ 0 := hba_ne i j
    simp only [coe_evalRingHom] at hmul ⊢
    field_simp [hne]; linarith
  -- Lagrange Identity 2: `∑ j, s j / (b j - a i) = c - a i`
  have hsum_s : ∀ i : Fin (n + 1), ∑ j : Fin n, s j / (b j - a i) = c - a i := fun i => by
    let H : Polynomial ℝ := FA - (X - C c) * FB
    have hFA_deg : FA.natDegree = n + 1 := by
      rw [prod_X_sub_C_natDegree, Finset.card_univ, Fintype.card_fin]
    have hFB_deg : FB.natDegree = n := by
      rw [prod_X_sub_C_natDegree, Finset.card_univ, Fintype.card_fin]
    have hQ_monic : ((X - C c) * FB).Monic := (monic_X_sub_C c).mul (prod_X_sub_C_monic _ _)
    have hQ_deg : ((X - C c) * FB).natDegree = n + 1 := by
      rw [natDegree_mul (monic_X_sub_C c).ne_zero (prod_X_sub_C_monic _ _).ne_zero,
        natDegree_X_sub_C, hFB_deg]; omega
    have hH_le : H.natDegree ≤ n + 1 :=
      le_trans (natDegree_sub_le _ _) (max_le hFA_deg.le hQ_deg.le)
    have hH_cn1 : H.coeff (n + 1) = 0 := by
      dsimp only [H]; rw [coeff_sub]
      have h1 : FA.coeff (n + 1) = 1 := by
        rw [← hFA_deg]; exact (prod_X_sub_C_monic _ _).leadingCoeff
      have h2 : ((X - C c) * FB).coeff (n + 1) = 1 := by rw [← hQ_deg]; exact hQ_monic.leadingCoeff
      rw [h1, h2, sub_self]
    have hH_le_n : H.natDegree ≤ n :=
      Nat.lt_succ_iff.mp (natDegree_lt_of_coeff_ge (by omega) hH_le hH_cn1)
    have hH_cn : H.coeff n = 0 := by
      dsimp only [H]; rw [coeff_sub, sub_mul, coeff_sub, coeff_C_mul]
      have hX : (X * FB).coeff n = FB.coeff (n - 1) := by
        have hne : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hne]
        exact coeff_X_mul FB (n - 1)
      have h1 : FA.coeff n = -∑ k : Fin (n + 1), a k := by
        have := prod_X_sub_C_coeff_sub_one Finset.univ a (by simp)
        simpa using this
      have h2 : FB.coeff (n - 1) = -∑ j : Fin n, b j := by
        have := prod_X_sub_C_coeff_sub_one Finset.univ b (by simp; omega)
        simpa using this
      have h3 : FB.coeff n = 1 := by rw [← hFB_deg]; exact (prod_X_sub_C_monic _ _).leadingCoeff
      rw [hX, h1, h2, h3, mul_one]
      dsimp only [c]; ring
    have hH_lt : H.natDegree < n := natDegree_lt_of_coeff_ge hn hH_le_n hH_cn
    have hlag := lagrange_eval_pos hb hH_lt
    have heval := congr_arg (fun P : Polynomial ℝ => P.eval (a i)) hlag
    rw [← coe_evalRingHom, map_sum, coe_evalRingHom] at heval
    have hLHS : H.eval (a i) = (c - a i) * FB.eval (a i) := by
      dsimp only [H]
      rw [eval_sub, eval_mul, eval_sub, eval_X, eval_C, hFA_eval,
        Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)]
      ring
    rw [hLHS] at heval
    have hterm : ∀ j : Fin n, (C (H.eval (b j) / prodB b j) *
        ∏ l ∈ (Finset.univ : Finset (Fin n)).erase j, (X - C (b l))).eval (a i) =
        FB.eval (a i) * (s j / (b j - a i)) := fun j => by
      rw [eval_mul, eval_C]
      have hHbj : H.eval (b j) = crossB a b j := by
        dsimp only [H]
        rw [eval_sub, eval_mul, hFA_eval, hFB_eval,
          Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), mul_zero, sub_zero]
        rfl
      rw [hHbj, hFB_erase_eval i j]
      dsimp only [s]; ring
    simp_rw [hterm, ← Finset.mul_sum] at heval
    exact mul_left_cancel₀ (hFB_ai_ne i) (by linarith)
  -- Off-diagonal sum: `∑ j, s j / ((b j - a i₁) * (b j - a i₂)) = -1` for `i₁ ≠ i₂`
  have hoff : ∀ {i₁ i₂ : Fin (n + 1)}, i₁ ≠ i₂ →
      ∑ j : Fin n, s j / ((b j - a i₁) * (b j - a i₂)) = -1 := fun {i₁ i₂} hne => by
    have hdiff : a i₁ - a i₂ ≠ 0 := sub_ne_zero.mpr (fun h => hne (ha.injective h))
    have hmul : (a i₁ - a i₂) * ∑ j : Fin n, s j / ((b j - a i₁) * (b j - a i₂)) =
        (a i₁ - a i₂) * (-1) := by
      rw [Finset.mul_sum]
      have hterm : ∀ j : Fin n,
          (a i₁ - a i₂) * (s j / ((b j - a i₁) * (b j - a i₂))) =
            s j / (b j - a i₁) - s j / (b j - a i₂) := fun j => by
        have h1 := hba_ne i₁ j; have h2 := hba_ne i₂ j
        field_simp [h1, h2]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, hsum_s i₁, hsum_s i₂]; ring
    exact mul_left_cancel₀ hdiff hmul
  -- Diagonal sum: `r i * ∑ j, s j / (b j - a i)^2 = 1 - r i`
  have hdiag : ∀ i : Fin (n + 1), r i * ∑ j : Fin n, s j / (b j - a i) ^ 2 = 1 - r i := fun i => by
    let GA : Polynomial ℝ := ∏ l ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, (X - C (a l))
    have hGA_deg : GA.natDegree = n := by
      rw [prod_X_sub_C_natDegree, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]; omega
    have hFB_deg : FB.natDegree = n := by
      rw [prod_X_sub_C_natDegree, Finset.card_univ, Fintype.card_fin]
    have hdiff_lt : (GA - FB).natDegree < n := by
      refine natDegree_lt_of_coeff_ge hn (le_trans (natDegree_sub_le _ _)
        (max_le hGA_deg.le hFB_deg.le)) ?_
      rw [coeff_sub]
      have h1 : GA.coeff n = 1 := by rw [← hGA_deg]; exact (prod_X_sub_C_monic _ _).leadingCoeff
      have h2 : FB.coeff n = 1 := by rw [← hFB_deg]; exact (prod_X_sub_C_monic _ _).leadingCoeff
      rw [h1, h2, sub_self]
    have hGA_eval : ∀ x : ℝ, GA.eval x =
        ∏ l ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, (x - a l) := fun x => by
      dsimp only [GA]; rw [← coe_evalRingHom, map_prod]
      exact Finset.prod_congr rfl (fun l _ => by simp [coe_evalRingHom])
    have hlag := lagrange_eval_pos hb hdiff_lt
    have heval := congr_arg (fun P : Polynomial ℝ => P.eval (a i)) hlag
    rw [eval_sub, hGA_eval, ← coe_evalRingHom, map_sum, coe_evalRingHom] at heval
    have hGA_ai : ∏ l ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, (a i - a l) =
        (-1 : ℝ) ^ n * prodA a i := by
      simpa only [prodB_eq, Nat.add_sub_cancel] using prodB_eq_neg_pow_prodA a i
    rw [hGA_ai, hFB_ai_eq i] at heval
    have hGA_bj : ∀ j : Fin n, (GA - FB).eval (b j) = crossB a b j / (b j - a i) := fun j => by
      rw [eval_sub, hGA_eval, hFB_eval, Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _),
        sub_zero]
      rw [crossB_eq]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      exact (mul_div_cancel_left₀ _ (hba_ne i j)).symm
    have hterm : ∀ j : Fin n, (C ((GA - FB).eval (b j) / prodB b j) *
        ∏ l ∈ (Finset.univ : Finset (Fin n)).erase j, (X - C (b l))).eval (a i) =
        ((-1 : ℝ) ^ n * crossA a b i) * (s j / (b j - a i) ^ 2) := fun j => by
      rw [eval_mul, eval_C, hGA_bj j, hFB_erase_eval i j, hFB_ai_eq i]
      dsimp only [s]; have h1 := hba_ne i j; have h2 := prodB_ne_zero hb j
      field_simp [h1, h2]
    simp_rw [hterm, ← Finset.mul_sum] at heval
    have hsign_ne : (-1 : ℝ) ^ n ≠ 0 := by positivity
    have hcancel : prodA a i - crossA a b i =
        crossA a b i * ∑ j : Fin n, s j / (b j - a i) ^ 2 :=
      mul_left_cancel₀ hsign_ne (by linarith)
    dsimp only [r]
    have hne : prodA a i ≠ 0 := prodA_ne_zero ha i
    field_simp [hne]; linarith
  -- Define signs and `(n + 1) × (n + 1)` matrix `U`
  let α : Fin (n + 1) → ℝ := fun i => poly.eval (-a i) / prodA a i
  let β : Fin n → ℝ := fun j => (-1 : ℝ) ^ n * poly.eval (-b j) / crossB a b j
  let sigA : Fin (n + 1) → ℝ := fun i => if α i < 0 then -1 else 1
  let sigB : Fin n → ℝ := fun j => if β j < 0 then -1 else 1
  have hsigA_sq : ∀ i, sigA i ^ 2 = 1 := fun i => by dsimp only [sigA]; split_ifs <;> norm_num
  have hsigB_sq : ∀ j, sigB j ^ 2 = 1 := fun j => by dsimp only [sigB]; split_ifs <;> norm_num
  let u : Fin (n + 1) → ℝ := fun i => sigA i * Real.sqrt (r i)
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun k i =>
    if h : k.1 < n then
      sigB ⟨k.1, h⟩ * u i * Real.sqrt (s ⟨k.1, h⟩) / (b ⟨k.1, h⟩ - a i)
    else u i
  have hU_cast : ∀ (j : Fin n) (i : Fin (n + 1)),
      U j.castSucc i = sigB j * u i * Real.sqrt (s j) / (b j - a i) := fun j i => by
    simp only [U, Matrix.of_apply, Fin.val_castSucc, j.2, ↓reduceDIte]
  have hU_last : ∀ i : Fin (n + 1), U (Fin.last n) i = u i := fun i => by
    simp only [U, Matrix.of_apply, Fin.val_last, lt_irrefl, ↓reduceDIte]
  have hUTU : Uᵀ * U = 1 := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply]
    rw [Fin.sum_univ_castSucc]
    simp_rw [hU_cast, hU_last]
    have hterm : ∀ j : Fin n,
        (sigB j * u i₁ * Real.sqrt (s j) / (b j - a i₁)) *
        (sigB j * u i₂ * Real.sqrt (s j) / (b j - a i₂)) =
        (u i₁ * u i₂) * (s j / ((b j - a i₁) * (b j - a i₂))) := fun j => by
      have hssq : Real.sqrt (s j) ^ 2 = s j := Real.sq_sqrt (hs_pos j).le
      have h1 := hba_ne i₁ j; have h2 := hba_ne i₂ j; have hbs := hsigB_sq j
      field_simp [h1, h2]
      rw [hbs, hssq]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    by_cases h12 : i₁ = i₂
    · subst h12; simp only [ite_true]
      have hu2 : u i₁ * u i₁ = r i₁ := by
        dsimp only [u]
        have hsq_a : sigA i₁ * sigA i₁ = 1 := by have := hsigA_sq i₁; linarith
        calc sigA i₁ * Real.sqrt (r i₁) * (sigA i₁ * Real.sqrt (r i₁))
            = (sigA i₁ * sigA i₁) * (Real.sqrt (r i₁) * Real.sqrt (r i₁)) := by ring
          _ = r i₁ := by rw [hsq_a, Real.mul_self_sqrt (hr_pos i₁).le, one_mul]
      have hsum_eq : ∑ j : Fin n, s j / ((b j - a i₁) * (b j - a i₁)) =
          ∑ j : Fin n, s j / (b j - a i₁) ^ 2 :=
        Finset.sum_congr rfl (fun j _ => by ring)
      rw [hsum_eq, hu2, hdiag i₁]; ring
    · simp only [h12, ite_false, hoff h12]; ring
  have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.mp hUTU
  -- State mapping
  have hα_eq : ∀ i : Fin (n + 1), u i * Real.sqrt (p i) = α i := fun i => by
    dsimp only [u]
    have hsq : (Real.sqrt (r i) * Real.sqrt (p i)) ^ 2 = α i ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hr_pos i).le, Real.sq_sqrt (hp_nn i)]
      dsimp only [r, p, α]
      have h1 : prodA a i ≠ 0 := prodA_ne_zero ha i
      have h2 : crossA a b i ≠ 0 := fun h => by
        have := hPA_CA_pos i; rw [h, mul_zero] at this; linarith
      field_simp [h1, h2]
    have habs : Real.sqrt (r i) * Real.sqrt (p i) = |α i| := by
      have hnn : 0 ≤ Real.sqrt (r i) * Real.sqrt (p i) := by positivity
      rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_sq_eq_abs]
    rw [mul_assoc, habs]
    dsimp only [sigA]
    split_ifs with hlt
    · rw [abs_of_neg hlt]; ring
    · rw [abs_of_nonneg (not_lt.mp hlt)]; ring
  have hstate_last : ∑ i : Fin (n + 1), U (Fin.last n) i * Real.sqrt (p i) = 0 := by
    simp_rw [hU_last, hα_eq]
    exact lagrange_zero_sum ha (by omega : poly.natDegree + 1 < n + 1)
  have hstate_cast : ∀ j : Fin n,
      ∑ i : Fin (n + 1), U j.castSucc i * Real.sqrt (p i) = Real.sqrt (q j) := fun j => by
    have hβ_eq : sigB j * Real.sqrt (s j) * β j = Real.sqrt (q j) := by
      have hsq : (Real.sqrt (s j) * |β j|) ^ 2 = q j := by
        rw [mul_pow, Real.sq_sqrt (hs_pos j).le, sq_abs]
        dsimp only [s, β, q]
        have h1 : prodB b j ≠ 0 := prodB_ne_zero hb j
        have h2 : crossB a b j ≠ 0 := fun h => by
          have := hCB_PB_neg j; rw [h, zero_mul, neg_zero] at this; linarith
        have hp2 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        field_simp [h1, h2]
        rw [hp2, one_mul]
      have habs : sigB j * β j = |β j| := by
        dsimp only [sigB]
        split_ifs with hlt
        · rw [abs_of_neg hlt]; ring
        · rw [abs_of_nonneg (not_lt.mp hlt)]; ring
      have hnn : 0 ≤ Real.sqrt (s j) * |β j| := by positivity
      calc sigB j * Real.sqrt (s j) * β j
          = Real.sqrt (s j) * (sigB j * β j) := by ring
        _ = Real.sqrt (s j) * |β j| := by rw [habs]
        _ = Real.sqrt ((Real.sqrt (s j) * |β j|) ^ 2) := (Real.sqrt_sq hnn).symm
        _ = Real.sqrt (q j) := by rw [hsq]
    have hlag := lagrange_eval_neg ha (by omega : poly.natDegree < n + 1)
    have heval := congr_arg (fun P : Polynomial ℝ => P.eval (-b j)) hlag
    rw [← coe_evalRingHom, map_sum, coe_evalRingHom] at heval
    have hterm_lag : ∀ i : Fin (n + 1), (C (poly.eval (-a i) / gridDenom a i) *
        ∏ l ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, (X + C (a l))).eval (-b j) =
        ((-1 : ℝ) ^ n * crossB a b j) * (α i / (b j - a i)) := fun i => by
      rw [eval_mul, eval_C, eval_prod]
      have hprod : ∏ l ∈ (Finset.univ : Finset (Fin (n + 1))).erase i,
          (X + C (a l)).eval (-b j) =
          (-1 : ℝ) ^ n * (crossB a b j / (b j - a i)) := by
        have h1 : ∀ l ∈ (Finset.univ : Finset (Fin (n + 1))).erase i,
            (X + C (a l)).eval (-b j) = (-1 : ℝ) * (b j - a l) := fun l _ => by
          simp; ring
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        simp only [Nat.add_sub_cancel]
        congr 1; rw [crossB_eq]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        exact (mul_div_cancel_left₀ _ (hba_ne i j)).symm
      rw [hprod]
      change (poly.eval (-a i) / prodA a i) * _ = _
      dsimp only [α]; ring
    simp_rw [hterm_lag, ← Finset.mul_sum] at heval
    have hsum_α : ∑ i : Fin (n + 1), α i / (b j - a i) = β j := by
      have hcb_ne : crossB a b j ≠ 0 := fun h => by
        have := hCB_PB_neg j; rw [h, zero_mul, neg_zero] at this; linarith
      have hp2 : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      dsimp only [β]
      field_simp [hcb_ne]
      calc (∑ i : Fin (n + 1), α i / (b j - a i)) * crossB a b j
          = (-1 : ℝ) ^ n * (((-1 : ℝ) ^ n * crossB a b j) *
              ∑ i : Fin (n + 1), α i / (b j - a i)) := by
              calc _ = (((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n)) *
                      (crossB a b j * ∑ i : Fin (n + 1), α i / (b j - a i)) := by rw [hp2]; ring
                _ = _ := by ring
        _ = (-1 : ℝ) ^ n * poly.eval (-b j) := by rw [← heval]
    have hUterm : ∀ i : Fin (n + 1), U j.castSucc i * Real.sqrt (p i) =
        (sigB j * Real.sqrt (s j)) * (α i / (b j - a i)) := fun i => by
      rw [hU_cast, ← hα_eq i]; ring
    simp_rw [hUterm, ← Finset.mul_sum, hsum_α]
    exact hβ_eq
  -- PSD bound for any `δ > 0`, `M_big ≥ δ + |c| + B / δ`
  refine ⟨U, hUTU, hUUT, hp_nn, hq_nn, hstate_cast, hstate_last, ?_⟩
  intro δ M_big hδ hMbig Db
  let UC : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := U.map Complex.ofReal
  let Hmat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    UCᴴ * Matrix.diagonal (fun k => (Db k : ℂ)) * UC - Matrix.diagonal (fun i => (a i : ℂ))
  have hH_entry : ∀ i₁ i₂ : Fin (n + 1),
      Hmat i₁ i₂ = ((if i₁ = i₂ then δ else 0) +
        u i₁ * u i₂ * (M_big + c - δ - a i₁ - a i₂) : ℝ) := by
    intro i₁ i₂
    have hreal : (∑ k : Fin (n + 1), U k i₁ * Db k * U k i₂) - (if i₁ = i₂ then a i₁ else 0) =
        (if i₁ = i₂ then δ else 0) + u i₁ * u i₂ * (M_big + c - δ - a i₁ - a i₂) := by
      rw [Fin.sum_univ_castSucc]
      have hlast_D : Db (Fin.last n) = M_big := by
        dsimp only [Db]; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
      have hcast_D : ∀ j : Fin n, Db j.castSucc = b j + δ := fun j => by
        dsimp only [Db]; simp only [Fin.val_castSucc, j.2, ↓reduceDIte]
      simp_rw [hU_cast, hU_last, hlast_D, hcast_D]
      have hterm : ∀ j : Fin n,
          (sigB j * u i₁ * Real.sqrt (s j) / (b j - a i₁)) * (b j + δ) *
          (sigB j * u i₂ * Real.sqrt (s j) / (b j - a i₂)) =
          u i₁ * u i₂ * (s j / (b j - a i₂)) +
          (a i₁ + δ) * (u i₁ * u i₂ * (s j / ((b j - a i₁) * (b j - a i₂)))) := fun j => by
        have hssq : Real.sqrt (s j) ^ 2 = s j := Real.sq_sqrt (hs_pos j).le
        have h1 := hba_ne i₁ j; have h2 := hba_ne i₂ j; have hbs := hsigB_sq j
        field_simp [h1, h2]
        rw [hbs, hssq]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum_s i₂]
      by_cases h12 : i₁ = i₂
      · subst h12; simp only [ite_true]
        have hu2 : u i₁ * u i₁ = r i₁ := by
          dsimp only [u]
          have hsq_a : sigA i₁ * sigA i₁ = 1 := by have := hsigA_sq i₁; linarith
          calc sigA i₁ * Real.sqrt (r i₁) * (sigA i₁ * Real.sqrt (r i₁))
              = (sigA i₁ * sigA i₁) * (Real.sqrt (r i₁) * Real.sqrt (r i₁)) := by ring
            _ = r i₁ := by rw [hsq_a, Real.mul_self_sqrt (hr_pos i₁).le, one_mul]
        have hsum_eq : ∑ j : Fin n, s j / ((b j - a i₁) * (b j - a i₁)) =
            ∑ j : Fin n, s j / (b j - a i₁) ^ 2 :=
          Finset.sum_congr rfl (fun j _ => by ring)
        rw [hsum_eq, hu2, hdiag i₁]
        have hu2' : u i₁ * M_big * u i₁ = r i₁ * M_big := by
          calc u i₁ * M_big * u i₁ = (u i₁ * u i₁) * M_big := by ring
            _ = r i₁ * M_big := by rw [hu2]
        rw [hu2']; ring
      · simp only [h12, ite_false, hoff h12]; ring
    dsimp only [Hmat, UC]
    simp only [Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Complex.star_def, Complex.conj_ofReal]
    rw [← hreal]
    push_cast
    have hsum_c : (∑ k : Fin (n + 1), (U k i₁ : ℂ) * (Db k : ℂ) * (U k i₂ : ℂ)) =
        ∑ k : Fin (n + 1), (U k i₁ : ℂ) * (Db k : ℂ) * (U k i₂ : ℂ) := rfl
    by_cases h12 : i₁ = i₂ <;> simp [h12]
  have hH_herm : Hmat.IsHermitian := by
    ext i₁ i₂
    simp only [conjTranspose_apply, hH_entry, Complex.star_def, Complex.conj_ofReal]
    congr 1; by_cases h : i₁ = i₂ <;> simp [h, Ne.symm]; ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH_herm (fun v => ?_)
  let αv : ℂ := ∑ i : Fin (n + 1), (u i : ℂ) * v i
  let βv : ℂ := ∑ i : Fin (n + 1), ((u i * a i : ℝ) : ℂ) * v i
  have hquad : star v ⬝ᵥ (Hmat *ᵥ v) =
      (((δ * ∑ i : Fin (n + 1), ‖v i‖ ^ 2) + (M_big + c - δ) * ‖αv‖ ^ 2 -
        2 * (star αv * βv).re : ℝ) : ℂ) := by
    have h1 : star v ⬝ᵥ (Hmat *ᵥ v) =
        (δ : ℂ) * (∑ i : Fin (n + 1), star (v i) * v i) +
        ((M_big + c - δ : ℝ) : ℂ) * (star αv * αv) -
        (star αv * βv + star βv * αv) := by
      simp only [dotProduct, mulVec, Pi.star_apply, hH_entry, αv, βv, star_sum, star_mul,
        Complex.star_def, Complex.conj_ofReal]
      have hdiag_s : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (starRingEnd ℂ) (v i) * ((((if i = j then δ else 0) : ℝ) : ℂ) * v j)) =
          (δ : ℂ) * ∑ i : Fin (n + 1), (starRingEnd ℂ) (v i) * v i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_eq_single i]
        · simp only [ite_true]; ring
        · intro j _ hji; simp [Ne.symm hji]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
      have hL : (∑ i : Fin (n + 1), (starRingEnd ℂ) (v i) *
          ∑ j : Fin (n + 1), (((if i = j then δ else 0) +
            u i * u j * (M_big + c - δ - a i - a j) : ℝ) : ℂ) * v j) =
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (starRingEnd ℂ) (v i) * ((((if i = j then δ else 0) : ℝ) : ℂ) * v j)) +
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (starRingEnd ℂ) (v i) *
              ((((u i * u j * (M_big + c - δ - a i - a j) : ℝ) : ℂ)) * v j)) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ =>
          Finset.sum_congr rfl (fun j _ => by push_cast; ring))
      have hR : ((M_big + c - δ : ℝ) : ℂ) *
            ((∑ i, (starRingEnd ℂ) (v i) * (u i : ℂ)) * ∑ j, (u j : ℂ) * v j) -
            ((∑ i, (starRingEnd ℂ) (v i) * (u i : ℂ)) * ∑ j, ((u j * a j : ℝ) : ℂ) * v j +
             (∑ i, (starRingEnd ℂ) (v i) * ((u i * a i : ℝ) : ℂ)) * ∑ j, (u j : ℂ) * v j) =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (starRingEnd ℂ) (v i) *
              ((((u i * u j * (M_big + c - δ - a i - a j) : ℝ) : ℂ)) * v j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by push_cast; ring))
      rw [hL, hdiag_s, ← hR]; ring
    rw [h1]
    have hnorm_sq : ∀ w : ℂ, star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre2 : star αv * βv + star βv * αv = ((2 * (star αv * βv).re : ℝ) : ℂ) := by
      have hconj : star βv * αv = star (star αv * βv) := by rw [star_mul, star_star, mul_comm]
      rw [hconj, Complex.star_def, Complex.add_conj]
    simp_rw [hnorm_sq, hre2]; push_cast; ring
  rw [hquad, Complex.nonneg_iff]
  refine ⟨?_, (Complex.ofReal_im _).symm⟩
  simp only [Complex.ofReal_re]
  have hB_eq : B = ∑ i : Fin (n + 1), (u i * a i) ^ 2 := by
    dsimp only [B, u, r]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hsq_a : sigA i ^ 2 = 1 := hsigA_sq i
    rw [mul_pow, mul_pow, hsq_a, one_mul, Real.sq_sqrt (hr_pos i).le]
  have hB_nn : 0 ≤ B := by rw [hB_eq]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hnorm_β : ‖βv‖ ^ 2 ≤ B * ∑ i : Fin (n + 1), ‖v i‖ ^ 2 := by
    have htri : ‖βv‖ ≤ ∑ i : Fin (n + 1), |u i * a i| * ‖v i‖ := by
      dsimp only [βv]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n + 1)))
      (fun i => |u i * a i|) (fun i => ‖v i‖)
    have hsq_eq : ∑ i : Fin (n + 1), |u i * a i| ^ 2 = B := by
      rw [hB_eq]; exact Finset.sum_congr rfl (fun i _ => sq_abs _)
    rw [hsq_eq] at hcs
    have htri_sq : ‖βv‖ ^ 2 ≤ (∑ i : Fin (n + 1), |u i * a i| * ‖v i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact le_trans htri_sq hcs
  have hcross_le : 2 * (star αv * βv).re ≤
      (B / δ) * ‖αv‖ ^ 2 + δ * ∑ i : Fin (n + 1), ‖v i‖ ^ 2 := by
    have h1 : (star αv * βv).re ≤ ‖αv‖ * ‖βv‖ := by
      calc (star αv * βv).re ≤ ‖star αv * βv‖ := Complex.re_le_norm _
        _ = ‖αv‖ * ‖βv‖ := by rw [norm_mul, norm_star]
    have h2 : 2 * (‖αv‖ * ‖βv‖) ≤ (B / δ) * ‖αv‖ ^ 2 + δ * ∑ i : Fin (n + 1), ‖v i‖ ^ 2 := by
      have hsq_nn : 0 ≤ (Real.sqrt (B / δ) * ‖αv‖ -
          Real.sqrt δ * Real.sqrt (∑ i : Fin (n + 1), ‖v i‖ ^ 2)) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (B / δ) * Real.sqrt δ = Real.sqrt B := by
        rw [← Real.sqrt_mul (div_nonneg hB_nn hδ.le), div_mul_cancel₀ _ hδ.ne']
      have hβ_le : ‖βv‖ ≤ Real.sqrt B * Real.sqrt (∑ i : Fin (n + 1), ‖v i‖ ^ 2) := by
        rw [← Real.sqrt_mul hB_nn, ← Real.sqrt_sq (norm_nonneg βv)]
        exact Real.sqrt_le_sqrt hnorm_β
      have hsum_nn : 0 ≤ ∑ i : Fin (n + 1), ‖v i‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have hmul_le : ‖αv‖ * ‖βv‖ ≤
          Real.sqrt B * (‖αv‖ * Real.sqrt (∑ i : Fin (n + 1), ‖v i‖ ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hβ_le (norm_nonneg αv); linarith
      have hexp : (Real.sqrt (B / δ) * ‖αv‖ -
            Real.sqrt δ * Real.sqrt (∑ i : Fin (n + 1), ‖v i‖ ^ 2)) ^ 2 =
          (B / δ) * ‖αv‖ ^ 2 + δ * ∑ i : Fin (n + 1), ‖v i‖ ^ 2 -
            2 * (Real.sqrt B * (‖αv‖ * Real.sqrt (∑ i : Fin (n + 1), ‖v i‖ ^ 2))) := by
        have h1s : Real.sqrt (B / δ) ^ 2 = B / δ := Real.sq_sqrt (div_nonneg hB_nn hδ.le)
        have h2s : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
        have h3s : Real.sqrt (∑ i : Fin (n + 1), ‖v i‖ ^ 2) ^ 2 = ∑ i : Fin (n + 1), ‖v i‖ ^ 2 :=
          Real.sq_sqrt hsum_nn
        calc _ = Real.sqrt (B / δ) ^ 2 * ‖αv‖ ^ 2 +
                Real.sqrt δ ^ 2 * Real.sqrt (∑ i : Fin (n + 1), ‖v i‖ ^ 2) ^ 2 -
                2 * ((Real.sqrt (B / δ) * Real.sqrt δ) *
                  (‖αv‖ * Real.sqrt (∑ i : Fin (n + 1), ‖v i‖ ^ 2))) := by ring
          _ = _ := by rw [h1s, h2s, h3s, hprod]
      linarith
    linarith
  have hcoef_nn : 0 ≤ M_big + c - δ - B / δ := by
    have := neg_abs_le c; linarith
  have hterm_nn : 0 ≤ (M_big + c - δ - B / δ) * ‖αv‖ ^ 2 := mul_nonneg hcoef_nn (sq_nonneg _)
  linarith


end Papers.arxiv_2507_04015
