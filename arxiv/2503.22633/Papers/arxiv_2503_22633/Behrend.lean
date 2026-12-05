module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22633.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Behrend 3-AP-Free Sets and Kronecker Power Equivalence Helpers

This module proves an elementary constructive Behrend 3-AP-free bound (`exists_behrend_apFree`)
together with Kronecker power restriction / equivalence helpers used for the asymptotic
restriction constructions in Section 4.3 of `arXiv:2503.22633`.
-/

public section

namespace Papers.arxiv_2503_22633

/-! ### Behrend 3-AP-Free Sets -/

private theorem baseDigits_inj {b : ℕ} (hb : 0 < b) :
    ∀ {d : ℕ} (u v : Fin d → ℕ),
      (∀ r, u r < b) → (∀ r, v r < b) →
      (∑ r : Fin d, u r * b ^ r.1) = (∑ r : Fin d, v r * b ^ r.1) → u = v
  | 0, _, _, _, _, _ => funext fun r => Fin.elim0 r
  | d + 1, u, v, hu, hv, hEq => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hEq
    have hsplit : ∀ f : Fin d → ℕ,
        (∑ r : Fin d, f r * b ^ r.succ.1) = b * ∑ r : Fin d, f r * b ^ r.1 := fun f => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Fin.val_succ, pow_succ]
      ring
    simp only [Fin.val_zero, pow_zero, mul_one] at hEq
    rw [hsplit (fun r => u r.succ), hsplit (fun r => v r.succ)] at hEq
    have hmod : u 0 = v 0 := by
      have hm := congrArg (· % b) hEq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hu 0), Nat.mod_eq_of_lt (hv 0)] at hm
      exact hm
    rw [hmod] at hEq
    have hdiv := Nat.mul_left_cancel hb (add_left_cancel hEq)
    have htail := baseDigits_inj hb (fun r => u r.succ) (fun r => v r.succ)
      (fun r => hu r.succ) (fun r => hv r.succ) hdiv
    ext ⟨i, hi⟩
    cases i with
    | zero => exact hmod
    | succ j => exact congr_fun htail ⟨j, Nat.lt_of_succ_lt_succ hi⟩

private theorem baseDigits_lt {b : ℕ} (hb : 0 < b) :
    ∀ {d : ℕ} (u : Fin d → ℕ), (∀ r, u r < b) →
      (∑ r : Fin d, u r * b ^ r.1) < b ^ d
  | 0, _, _ => by simp
  | d + 1, u, hu => by
    rw [Fin.sum_univ_succ]
    have hsplit :
        (∑ r : Fin d, u r.succ * b ^ r.succ.1) = b * ∑ r : Fin d, u r.succ * b ^ r.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Fin.val_succ, pow_succ]
      ring
    simp only [Fin.val_zero, pow_zero, mul_one]
    rw [hsplit, pow_succ']
    have htail : (∑ r : Fin d, u r.succ * b ^ r.1) ≤ b ^ d - 1 :=
      Nat.le_pred_of_lt (baseDigits_lt hb (fun r => u r.succ) fun r => hu r.succ)
    have hu0 : u 0 ≤ b - 1 := Nat.le_pred_of_lt (hu 0)
    have hbd : 1 ≤ b ^ d := Nat.one_le_pow d b hb
    have hb_bd : b ≤ b * b ^ d := Nat.le_mul_of_pos_right b hbd
    calc
      u 0 + b * (∑ r : Fin d, u r.succ * b ^ r.1)
          ≤ (b - 1) + b * (b ^ d - 1) := by gcongr
      _ = (b - 1) + (b * b ^ d - b) := by rw [Nat.mul_sub_left_distrib, mul_one]
      _ = b * b ^ d - 1 := by omega
      _ < b * b ^ d := Nat.sub_lt (by positivity) Nat.one_pos

/-- Elementary Behrend 3-AP-free construction: for `d ≥ 1, K ≥ 1`, there exists `B ⊆ [0, (2K)^d)`
with `a + b = 2c → a = b = c` and `K^d ≤ |B| * (d * K^2 + 1)`. -/
theorem exists_behrend_apFree (d K : ℕ) (_hd : 1 ≤ d) (hK : 1 ≤ K) :
    ∃ B : Finset ℕ,
      (∀ x ∈ B, x < (2 * K) ^ d) ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + b = 2 * c → a = b ∧ b = c) ∧
      K ^ d ≤ B.card * (d * K ^ 2 + 1) := by
  let digitsVal : (Fin d → Fin K) → ℕ := fun x => ∑ r : Fin d, (x r).1 * (2 * K) ^ r.1
  let normSqNat : (Fin d → Fin K) → ℕ := fun x => ∑ r : Fin d, (x r).1 ^ 2
  have h2K : 0 < 2 * K := by omega
  have hval_inj : Function.Injective digitsVal := by
    intro x y hxy
    have h := baseDigits_inj h2K (fun r => (x r).1) (fun r => (y r).1)
      (fun r => lt_trans (x r).isLt (by omega))
      (fun r => lt_trans (y r).isLt (by omega)) hxy
    ext r
    exact congr_fun h r
  have hnorm_lt : ∀ x : Fin d → Fin K, normSqNat x ∈ Finset.range (d * K ^ 2 + 1) := by
    intro x
    rw [Finset.mem_range]
    have hle : normSqNat x ≤ ∑ _r : Fin d, K ^ 2 := by
      refine Finset.sum_le_sum fun r _ => ?_
      exact Nat.pow_le_pow_left (x r).isLt.le 2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin d → Fin K)))
    (f := normSqNat) (t := Finset.range (d * K ^ 2 + 1)) (fun x _ => hnorm_lt x)
  simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_fun] at hpart
  have hex_shell : ∃ s ∈ Finset.range (d * K ^ 2 + 1),
      K ^ d ≤ ((Finset.univ : Finset (Fin d → Fin K)).filter (fun x => normSqNat x = s)).card *
        (d * K ^ 2 + 1) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ s ∈ Finset.range (d * K ^ 2 + 1),
        ((Finset.univ : Finset (Fin d → Fin K)).filter (fun x => normSqNat x = s)).card *
          (d * K ^ 2 + 1) <
        ∑ _s ∈ Finset.range (d * K ^ 2 + 1), K ^ d :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun s hs =>
        hnone s hs
    rw [← Finset.sum_mul, ← hpart] at hlt
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
    nlinarith
  rcases hex_shell with ⟨s, _, hs_card⟩
  let Shell : Finset (Fin d → Fin K) := Finset.univ.filter (fun x => normSqNat x = s)
  refine ⟨Shell.image digitsVal, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨v, _, rfl⟩
    exact baseDigits_lt h2K (fun r => (v r).1) fun r => lt_trans (v r).isLt (by omega)
  · intro a ha b hb c hc habc
    rw [Finset.mem_image] at ha hb hc
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    rcases hc with ⟨z, hz, rfl⟩
    simp only [Shell, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hz
    have hsum_eq : (∑ r : Fin d, ((x r).1 + (y r).1) * (2 * K) ^ r.1) =
        ∑ r : Fin d, (2 * (z r).1) * (2 * K) ^ r.1 := by
      calc
        (∑ r : Fin d, ((x r).1 + (y r).1) * (2 * K) ^ r.1)
            = digitsVal x + digitsVal y := by
              simp only [digitsVal, Nat.add_mul, Finset.sum_add_distrib]
        _ = 2 * digitsVal z := habc
        _ = ∑ r : Fin d, (2 * (z r).1) * (2 * K) ^ r.1 := by
              simp only [digitsVal, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
    have hcoord := baseDigits_inj h2K (fun r => (x r).1 + (y r).1) (fun r => 2 * (z r).1)
      (fun r => by have hx1 := (x r).isLt; have hy1 := (y r).isLt; omega)
      (fun r => by have hz1 := (z r).isLt; omega) hsum_eq
    have hdiff_sq : (∑ r : Fin d, (((x r).1 : ℤ) - ((y r).1 : ℤ)) ^ 2) = 0 := by
      have hterm : ∀ r : Fin d, (((x r).1 : ℤ) - ((y r).1 : ℤ)) ^ 2 =
          2 * ((x r).1 : ℤ) ^ 2 + 2 * ((y r).1 : ℤ) ^ 2 - 4 * ((z r).1 : ℤ) ^ 2 := fun r => by
        have hcr : ((x r).1 : ℤ) + ((y r).1 : ℤ) = 2 * ((z r).1 : ℤ) := by
          exact_mod_cast congr_fun hcoord r
        nlinarith
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hx_z : (∑ r : Fin d, ((x r).1 : ℤ) ^ 2) = (s : ℤ) := by
        exact_mod_cast hx
      have hy_z : (∑ r : Fin d, ((y r).1 : ℤ) ^ 2) = (s : ℤ) := by
        exact_mod_cast hy
      have hz_z : (∑ r : Fin d, ((z r).1 : ℤ) ^ 2) = (s : ℤ) := by
        exact_mod_cast hz
      rw [hx_z, hy_z, hz_z]
      ring
    have hxy_eq : x = y := by
      ext r
      have hnonneg : ∀ r ∈ (Finset.univ : Finset (Fin d)),
          0 ≤ (((x r).1 : ℤ) - ((y r).1 : ℤ)) ^ 2 := fun _ _ => sq_nonneg _
      have hr0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_sq r (Finset.mem_univ r)
      have hr1 : ((x r).1 : ℤ) = ((y r).1 : ℤ) := sub_eq_zero.mp (sq_eq_zero_iff.mp hr0)
      exact_mod_cast hr1
    subst hxy_eq
    have hxz_eq : x = z := by
      ext r
      have hcr := congr_fun hcoord r
      omega
    subst hxz_eq
    exact ⟨rfl, rfl⟩
  · rw [Finset.card_image_of_injective _ hval_inj]
    exact hs_card

/-! ### Kronecker Product & Kronecker Power Helpers -/

/-- Equivalence between `k`-tuples `Fin k → Fin d` and `Fin (d ^ k)`. -/
@[expose] def finPowEquiv : (k d : ℕ) → (Fin k → Fin d) ≃ Fin (d ^ k)
  | 0, d =>
    { toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ i => Fin.elim0 i
      left_inv := fun f => funext fun i => Fin.elim0 i
      right_inv := fun i => Fin.ext (by
        have h := i.isLt
        simp only [pow_zero] at h
        exact (Nat.lt_one_iff.mp h).symm) }
  | k + 1, d =>
    { toFun := fun f =>
        finProdFinEquiv (finPowEquiv k d (fun ℓ => f ℓ.castSucc), f (Fin.last k))
      invFun := fun i =>
        let p := finProdFinEquiv.symm i
        @Fin.snoc k (fun _ => Fin d) ((finPowEquiv k d).symm p.1) p.2
      left_inv := fun f => funext fun ℓ => by
        refine Fin.lastCases ?_ (fun j => ?_) ℓ
        · simp only [Fin.snoc_last, Equiv.symm_apply_apply]
        · simp only [Fin.snoc_castSucc, Equiv.symm_apply_apply]
      right_inv := fun i => by
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Equiv.apply_symm_apply]
        exact Equiv.apply_symm_apply finProdFinEquiv i }

theorem kronPow3_eval {a b c : ℕ} (T : Tensor3 a b c) :
    ∀ (N : ℕ) (x : Fin N → Fin a) (y : Fin N → Fin b) (z : Fin N → Fin c),
      kronPow3 T N (finPowEquiv N a x) (finPowEquiv N b y) (finPowEquiv N c z) =
        ∏ ℓ : Fin N, T (x ℓ) (y ℓ) (z ℓ)
  | 0, _, _, _ => by simp [kronPow3]
  | N + 1, x, y, z => by
    have hfp : ∀ {d : ℕ} (u : Fin (N + 1) → Fin d),
        finProdFinEquiv.symm (finPowEquiv (N + 1) d u) =
          (finPowEquiv N d (fun ℓ => u ℓ.castSucc), u (Fin.last N)) := fun u =>
      Equiv.symm_apply_apply finProdFinEquiv _
    refine (kronProd3_apply (kronPow3 T N) T (finPowEquiv (N + 1) a x)
      (finPowEquiv (N + 1) b y) (finPowEquiv (N + 1) c z)).trans ?_
    erw [hfp, hfp, hfp]
    rw [kronPow3_eval T N, Fin.prod_univ_castSucc]

/-- Equivalence between tensors differing by coordinate bijections gives `Equiv3`. -/
theorem equiv3_of_equiv {a b c a' b' c' : ℕ}
    (ea : Fin a ≃ Fin a') (eb : Fin b ≃ Fin b') (ec : Fin c ≃ Fin c')
    (T : Tensor3 a b c) (S : Tensor3 a' b' c')
    (hTS : ∀ i j k, S (ea i) (eb j) (ec k) = T i j k) :
    Equiv3 T S := by
  let permMat : ∀ {m m' : ℕ}, (Fin m ≃ Fin m') → Matrix (Fin m') (Fin m) ℂ := fun e =>
    Matrix.of fun r s => if r = e s then 1 else 0
  let permMatInv : ∀ {m m' : ℕ}, (Fin m ≃ Fin m') → Matrix (Fin m) (Fin m') ℂ := fun e =>
    Matrix.of fun r s => if e r = s then 1 else 0
  have h1 : map3 (permMat ea) (permMat eb) (permMat ec) T = S := by
    ext i' j' k'
    simp only [map3_apply, permMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (ea.symm i')]
    · rw [Finset.sum_eq_single (eb.symm j')]
      · rw [Finset.sum_eq_single (ec.symm k')]
        · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one, one_mul]
          simpa using (hTS (ea.symm i') (eb.symm j') (ec.symm k')).symm
        · intro k _ hk
          have hne : k' ≠ ec k := fun h => hk (ec.symm_apply_eq.mpr h).symm
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro j _ hj
        refine Finset.sum_eq_zero fun _ _ => ?_
        have hne : j' ≠ eb j := fun h => hj (eb.symm_apply_eq.mpr h).symm
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hi
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      have hne : i' ≠ ea i := fun h => hi (ea.symm_apply_eq.mpr h).symm
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : map3 (permMatInv ea) (permMatInv eb) (permMatInv ec) S = T := by
    ext i j k
    simp only [map3_apply, permMatInv, Matrix.of_apply]
    rw [Finset.sum_eq_single (ea i)]
    · rw [Finset.sum_eq_single (eb j)]
      · rw [Finset.sum_eq_single (ec k)]
        · simp [hTS i j k]
        · intro k' _ hk'; simp [hk'.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun _ _ => ?_
        simp [hj'.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      simp [hi'.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  exact ⟨⟨permMat ea, permMat eb, permMat ec, h1⟩,
    ⟨permMatInv ea, permMatInv eb, permMatInv ec, h2⟩⟩

theorem equiv3_kronPow3_unitTensor3 (r n : ℕ) :
    Equiv3 (kronPow3 (unitTensor3 r) n) (unitTensor3 (r ^ n)) := by
  have heq : kronPow3 (unitTensor3 r) n = unitTensor3 (r ^ n) := by
    ext i j k
    let x := (finPowEquiv n r).symm i
    let y := (finPowEquiv n r).symm j
    let z := (finPowEquiv n r).symm k
    have hi : i = finPowEquiv n r x := (Equiv.apply_symm_apply _ _).symm
    have hj : j = finPowEquiv n r y := (Equiv.apply_symm_apply _ _).symm
    have hk : k = finPowEquiv n r z := (Equiv.apply_symm_apply _ _).symm
    rw [hi, hj, hk, kronPow3_eval]
    simp only [unitTensor3_apply]
    by_cases h : ∀ ℓ : Fin n, x ℓ = y ℓ ∧ y ℓ = z ℓ
    · have hij : finPowEquiv n r x = finPowEquiv n r y :=
        congrArg (finPowEquiv n r) (funext fun ℓ => (h ℓ).1)
      have hjk : finPowEquiv n r y = finPowEquiv n r z :=
        congrArg (finPowEquiv n r) (funext fun ℓ => (h ℓ).2)
      simp [h, hij, hjk]
    · push Not at h
      rcases h with ⟨ℓ₀, hℓ₀⟩
      have h0 : (if x ℓ₀ = y ℓ₀ ∧ y ℓ₀ = z ℓ₀ then (1 : ℂ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun hc => absurd hc (fun ⟨h1, h2⟩ => hℓ₀ h1 h2)
      have hprod0 : (∏ ℓ : Fin n, if x ℓ = y ℓ ∧ y ℓ = z ℓ then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ℓ₀) h0
      have hneg : ¬ (finPowEquiv n r x = finPowEquiv n r y ∧
          finPowEquiv n r y = finPowEquiv n r z) := fun ⟨h1, h2⟩ =>
        hℓ₀ (congr_fun (Equiv.injective (finPowEquiv n r) h1) ℓ₀)
          (congr_fun (Equiv.injective (finPowEquiv n r) h2) ℓ₀)
      rw [hprod0, ite_eq_right_iff.mpr fun h => False.elim (hneg h)]
  rw [heq]
  exact ⟨RestrictsTo3.refl _, RestrictsTo3.refl _⟩

theorem equiv3_kronPow3_matmulTensorSq (m n : ℕ) :
    Equiv3 (kronPow3 (matmulTensorSq m) n) (matmulTensorSq (m ^ n)) := by
  let splitMM : (Fin n → Fin (m * m)) ≃ Fin (m ^ n * m ^ n) :=
    { toFun := fun f =>
        finProdFinEquiv
          (finPowEquiv n m (fun ℓ => (finProdFinEquiv.symm (f ℓ)).1),
           finPowEquiv n m (fun ℓ => (finProdFinEquiv.symm (f ℓ)).2))
      invFun := fun i ℓ =>
        let p := finProdFinEquiv.symm i
        finProdFinEquiv (((finPowEquiv n m).symm p.1) ℓ, ((finPowEquiv n m).symm p.2) ℓ)
      left_inv := fun f => funext fun ℓ => by
        simp only [Equiv.symm_apply_apply]
        exact Equiv.apply_symm_apply finProdFinEquiv (f ℓ)
      right_inv := fun i => by
        simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        exact Equiv.apply_symm_apply finProdFinEquiv i }
  let e : Fin ((m * m) ^ n) ≃ Fin (m ^ n * m ^ n) := (finPowEquiv n (m * m)).symm.trans splitMM
  refine equiv3_of_equiv e e e _ _ fun x' y' z' => ?_
  let x := (finPowEquiv n (m * m)).symm x'
  let y := (finPowEquiv n (m * m)).symm y'
  let z := (finPowEquiv n (m * m)).symm z'
  have hx' : x' = finPowEquiv n (m * m) x := (Equiv.apply_symm_apply _ _).symm
  have hy' : y' = finPowEquiv n (m * m) y := (Equiv.apply_symm_apply _ _).symm
  have hz' : z' = finPowEquiv n (m * m) z := (Equiv.apply_symm_apply _ _).symm
  rw [hx', hy', hz', kronPow3_eval]
  have he : ∀ u, e (finPowEquiv n (m * m) u) = splitMM u := fun u => by
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [he x, he y, he z]
  simp only [matmulTensorSq_eq, matmulTensor3_apply, splitMM, Equiv.coe_fn_mk,
    Equiv.symm_apply_apply]
  by_cases h : ∀ ℓ : Fin n,
      (finProdFinEquiv.symm (x ℓ)).2 = (finProdFinEquiv.symm (y ℓ)).1 ∧
      (finProdFinEquiv.symm (y ℓ)).2 = (finProdFinEquiv.symm (z ℓ)).1 ∧
      (finProdFinEquiv.symm (z ℓ)).2 = (finProdFinEquiv.symm (x ℓ)).1
  · have h1 : finPowEquiv n m (fun ℓ => (finProdFinEquiv.symm (x ℓ)).2) =
        finPowEquiv n m (fun ℓ => (finProdFinEquiv.symm (y ℓ)).1) :=
      congrArg (finPowEquiv n m) (funext fun ℓ => (h ℓ).1)
    have h2 : finPowEquiv n m (fun ℓ => (finProdFinEquiv.symm (y ℓ)).2) =
        finPowEquiv n m (fun ℓ => (finProdFinEquiv.symm (z ℓ)).1) :=
      congrArg (finPowEquiv n m) (funext fun ℓ => (h ℓ).2.1)
    have h3 : finPowEquiv n m (fun ℓ => (finProdFinEquiv.symm (z ℓ)).2) =
        finPowEquiv n m (fun ℓ => (finProdFinEquiv.symm (x ℓ)).1) :=
      congrArg (finPowEquiv n m) (funext fun ℓ => (h ℓ).2.2)
    have hprod1 : (∏ ℓ : Fin n, if (finProdFinEquiv.symm (x ℓ)).2 =
        (finProdFinEquiv.symm (y ℓ)).1 ∧
        (finProdFinEquiv.symm (y ℓ)).2 = (finProdFinEquiv.symm (z ℓ)).1 ∧
        (finProdFinEquiv.symm (z ℓ)).2 = (finProdFinEquiv.symm (x ℓ)).1
        then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun ℓ _ => by simp only [h ℓ, and_self, ↓reduceIte]
    simp only [h1, h2, h3, and_self, ↓reduceIte, hprod1]
  · push Not at h
    rcases h with ⟨ℓ₀, hℓ₀⟩
    have h0 : (if (finProdFinEquiv.symm (x ℓ₀)).2 = (finProdFinEquiv.symm (y ℓ₀)).1 ∧
        (finProdFinEquiv.symm (y ℓ₀)).2 = (finProdFinEquiv.symm (z ℓ₀)).1 ∧
        (finProdFinEquiv.symm (z ℓ₀)).2 = (finProdFinEquiv.symm (x ℓ₀)).1
        then (1 : ℂ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun hc => False.elim (hℓ₀ hc.1 hc.2.1 hc.2.2)
    have hprod0 : (∏ ℓ : Fin n,
        if (finProdFinEquiv.symm (x ℓ)).2 = (finProdFinEquiv.symm (y ℓ)).1 ∧
          (finProdFinEquiv.symm (y ℓ)).2 = (finProdFinEquiv.symm (z ℓ)).1 ∧
          (finProdFinEquiv.symm (z ℓ)).2 = (finProdFinEquiv.symm (x ℓ)).1
        then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ℓ₀) h0
    have hneg : ¬ (finPowEquiv n m (fun ℓ => (finProdFinEquiv.symm (x ℓ)).2) =
          finPowEquiv n m (fun ℓ => (finProdFinEquiv.symm (y ℓ)).1) ∧
        finPowEquiv n m (fun ℓ => (finProdFinEquiv.symm (y ℓ)).2) =
          finPowEquiv n m (fun ℓ => (finProdFinEquiv.symm (z ℓ)).1) ∧
        finPowEquiv n m (fun ℓ => (finProdFinEquiv.symm (z ℓ)).2) =
          finPowEquiv n m (fun ℓ => (finProdFinEquiv.symm (x ℓ)).1)) := fun ⟨h1, h2, h3⟩ =>
      hℓ₀ (congr_fun (Equiv.injective (finPowEquiv n m) h1) ℓ₀)
        (congr_fun (Equiv.injective (finPowEquiv n m) h2) ℓ₀)
        (congr_fun (Equiv.injective (finPowEquiv n m) h3) ℓ₀)
    rw [hprod0, ite_eq_right_iff.mpr fun h => False.elim (hneg h)]

theorem restrictsTo3_kronProd3 {a₁ b₁ c₁ a₂ b₂ c₂ a₁' b₁' c₁' a₂' b₂' c₂' : ℕ}
    {T₁ : Tensor3 a₁ b₁ c₁} {S₁ : Tensor3 a₁' b₁' c₁'}
    {T₂ : Tensor3 a₂ b₂ c₂} {S₂ : Tensor3 a₂' b₂' c₂'}
    (h₁ : RestrictsTo3 T₁ S₁) (h₂ : RestrictsTo3 T₂ S₂) :
    RestrictsTo3 (kronProd3 T₁ T₂) (kronProd3 S₁ S₂) := by
  rcases h₁ with ⟨A₁, B₁, C₁, rfl⟩
  rcases h₂ with ⟨A₂, B₂, C₂, rfl⟩
  let kronMat : ∀ {m₁ m₂ m₁' m₂' : ℕ},
      Matrix (Fin m₁') (Fin m₁) ℂ → Matrix (Fin m₂') (Fin m₂) ℂ →
        Matrix (Fin (m₁' * m₂')) (Fin (m₁ * m₂)) ℂ := fun M₁ M₂ =>
    Matrix.of fun r s =>
      let pr := finProdFinEquiv.symm r
      let ps := finProdFinEquiv.symm s
      M₁ pr.1 ps.1 * M₂ pr.2 ps.2
  refine ⟨kronMat A₁ A₂, kronMat B₁ B₂, kronMat C₁ C₂, ?_⟩
  ext i j k
  simp only [map3_apply, kronProd3_apply, kronMat, Matrix.of_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Equiv.symm_apply_apply]
  have h1 :
      (∑ x₁ : Fin a₁, ∑ x₂ : Fin a₂, ∑ y₁ : Fin b₁, ∑ y₂ : Fin b₂, ∑ z₁ : Fin c₁, ∑ z₂ : Fin c₂,
        (A₁ (finProdFinEquiv.symm i).1 x₁ * A₂ (finProdFinEquiv.symm i).2 x₂) *
          (B₁ (finProdFinEquiv.symm j).1 y₁ * B₂ (finProdFinEquiv.symm j).2 y₂) *
          (C₁ (finProdFinEquiv.symm k).1 z₁ * C₂ (finProdFinEquiv.symm k).2 z₂) *
          (T₁ x₁ y₁ z₁ * T₂ x₂ y₂ z₂)) =
      ∑ x₁ : Fin a₁, ∑ y₁ : Fin b₁, ∑ z₁ : Fin c₁, ∑ x₂ : Fin a₂, ∑ y₂ : Fin b₂, ∑ z₂ : Fin c₂,
        (A₁ (finProdFinEquiv.symm i).1 x₁ * B₁ (finProdFinEquiv.symm j).1 y₁ *
          C₁ (finProdFinEquiv.symm k).1 z₁ * T₁ x₁ y₁ z₁) *
        (A₂ (finProdFinEquiv.symm i).2 x₂ * B₂ (finProdFinEquiv.symm j).2 y₂ *
          C₂ (finProdFinEquiv.symm k).2 z₂ * T₂ x₂ y₂ z₂) := by
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    have hs1 :
        (∑ x₂ : Fin a₂, ∑ y₂ : Fin b₂, ∑ z₁ : Fin c₁, ∑ z₂ : Fin c₂,
          (A₁ (finProdFinEquiv.symm i).1 x₁ * A₂ (finProdFinEquiv.symm i).2 x₂) *
            (B₁ (finProdFinEquiv.symm j).1 y₁ * B₂ (finProdFinEquiv.symm j).2 y₂) *
            (C₁ (finProdFinEquiv.symm k).1 z₁ * C₂ (finProdFinEquiv.symm k).2 z₂) *
            (T₁ x₁ y₁ z₁ * T₂ x₂ y₂ z₂)) =
        ∑ x₂ : Fin a₂, ∑ z₁ : Fin c₁, ∑ y₂ : Fin b₂, ∑ z₂ : Fin c₂,
          (A₁ (finProdFinEquiv.symm i).1 x₁ * B₁ (finProdFinEquiv.symm j).1 y₁ *
            C₁ (finProdFinEquiv.symm k).1 z₁ * T₁ x₁ y₁ z₁) *
          (A₂ (finProdFinEquiv.symm i).2 x₂ * B₂ (finProdFinEquiv.symm j).2 y₂ *
            C₂ (finProdFinEquiv.symm k).2 z₂ * T₂ x₂ y₂ z₂) := by
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun y₂ _ =>
        Finset.sum_congr rfl fun z₂ _ => by ring
    rw [hs1, Finset.sum_comm]
  rw [h1]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]

theorem restrictsTo3_kronPow3 {a b c a' b' c' : ℕ}
    {T : Tensor3 a b c} {S : Tensor3 a' b' c'} (h : RestrictsTo3 T S) :
    ∀ n : ℕ, RestrictsTo3 (kronPow3 T n) (kronPow3 S n)
  | 0 => RestrictsTo3.refl _
  | n + 1 => restrictsTo3_kronProd3 (restrictsTo3_kronPow3 h n) h

end Papers.arxiv_2503_22633
