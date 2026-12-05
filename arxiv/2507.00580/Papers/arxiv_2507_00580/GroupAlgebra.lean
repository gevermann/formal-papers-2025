module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Parvathi, A. Tamilselvi, D. Hepsi,
   "Study of $p$-Young tableaux, Robinson-Schensted correspondence and the lacunary Cauchy
   identity of group algebras $KG_{r}$ and $KSG_{r}$", arXiv:2507.00580,
   https://arxiv.org/abs/2507.00580. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_00580/README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
public import TauCeti.RingTheory.Idempotents.Primitive.Decomposition
public import Papers.arxiv_2507_00580.Idempotents
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Matrix Units and Primitive Orthogonal Conjugate Idempotents for $KG_r$ and $KSG_r$

This module completes Section 2 (`Paper2rsl.tex`, lines 161–182) of M. Parvathi, A. Tamilselvi,
and D. Hepsi (*arXiv:2507.00580v1*) on top of `Papers.arxiv_2507_00580.Idempotents`:

- **Conjugation and commutation**: $\tau$-conjugation of $E^{(r, s)}_{\rho^i}$ and
  $\mathbb{E}^{(r, s)}_{\rho^i}$, and commutation with $T^{(r, s)}_l$.
- **Matrix units**: `matrixUnitGr` and `matrixUnitSGr`,
  with intra-block and inter-block multiplication laws and non-vanishing.
- **Primitive orthogonal conjugate idempotents**:
  primitivity, mutual orthogonality, mutual $\tau$-conjugacy, and left-ideal dimension
  $p^{s - 1}(p - 1)$ via the complete Wedderburn basis of $KG_r$ and $KSG_r$, together with
  a non-vacuity witness over $\mathbb{C}$ at $p = 3, r = 2$.
-/

public section

namespace Papers.arxiv_2507_00580

/-! ### Part 1: Semidirect-Product Wedderburn Engine -/

private theorem pow_eq_pow_of_mod_eq {M : Type*} [Monoid M] {x : M} {N : ℕ}
    (hx : x ^ N = 1) {a b : ℕ} (hab : a % N = b % N) : x ^ a = x ^ b := by
  rw [← Nat.div_add_mod a N, ← Nat.div_add_mod b N, hab]; simp [pow_add, pow_mul, hx]

private theorem single_zpow_mul_single_zpow {K G : Type*} [Field K] [Group G] (h : G) (a b : ℤ) :
    MonoidAlgebra.single (h ^ a) (1 : K) * MonoidAlgebra.single (h ^ b) (1 : K) =
      MonoidAlgebra.single (h ^ (a + b)) (1 : K) := by
  rw [MonoidAlgebra.single_mul_single, one_mul, ← zpow_add]

private theorem single_zpow_mul_inv {K G : Type*} [Field K] [Group G] (h : G) (a : ℤ) :
    MonoidAlgebra.single (h ^ a) (1 : K) * MonoidAlgebra.single (h ^ (-a)) (1 : K) = 1 := by
  rw [single_zpow_mul_single_zpow, add_neg_cancel, zpow_zero, MonoidAlgebra.one_def]

private structure SemidirectCtx (G : Type*) [Group G] (p r m : ℕ) (t : (ZMod (p ^ r))ˣ) where
  hp : p.Prime
  hodd : Odd p
  hr : 1 ≤ r
  hm : m ≤ r
  ht : orderOf t = unitOrder p r
  g₀ : G
  τ₀ : G
  hg_ord : ∀ j : ℕ, g₀ ^ j = 1 ↔ p ^ m ∣ j
  hτ_ord : ∀ j : ℕ, τ₀ ^ j = 1 ↔ unitOrder p r ∣ j
  hdisj : ∀ a b : ℕ, τ₀ ^ a * g₀ ^ b = 1 → τ₀ ^ a = 1 ∧ g₀ ^ b = 1
  hconj : ∀ (z : ℤ) (j : ℕ),
    τ₀ ^ (-z) * g₀ ^ j * τ₀ ^ z = g₀ ^ (((t ^ z : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val * j)
  hcard : Nat.card G = p ^ m * unitOrder p r

private theorem SemidirectCtx.hg_pow {G : Type*} [Group G] {p r m : ℕ} {t : (ZMod (p ^ r))ˣ}
    (C : SemidirectCtx G p r m t) : C.g₀ ^ (p ^ m) = 1 := (C.hg_ord _).mpr dvd_rfl

private theorem SemidirectCtx.hτ_pow {G : Type*} [Group G] {p r m : ℕ} {t : (ZMod (p ^ r))ˣ}
    (C : SemidirectCtx G p r m t) : C.τ₀ ^ unitOrder p r = 1 := (C.hτ_ord _).mpr dvd_rfl

private theorem SemidirectCtx.hτ_stratum_ord {G : Type*} [Group G] {p r m s : ℕ}
    {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t) (hs : 1 ≤ s) (hsr : s ≤ r) (j : ℕ) :
    (C.τ₀ ^ (p ^ (s - 1) * (p - 1))) ^ j = 1 ↔ p ^ (r - s) ∣ j := by
  have hpos : 0 < p ^ (s - 1) * (p - 1) :=
    Nat.mul_pos (pow_pos C.hp.pos _) (Nat.sub_pos_of_lt C.hp.one_lt)
  have hexp : unitOrder p r = p ^ (r - s) * (p ^ (s - 1) * (p - 1)) := by
    rw [unitOrder_def, ← mul_assoc, ← pow_add, show (r - s) + (s - 1) = r - 1 by omega]
  rw [← pow_mul, C.hτ_ord, hexp, mul_comm (p ^ (s - 1) * (p - 1)) j]
  exact Nat.mul_dvd_mul_iff_right hpos

private theorem SemidirectCtx.conj_avg {K G : Type*} [Field K] [Group G] {p r m : ℕ}
    {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t)
    {ρ : K} (hρ : ρ ^ (p ^ m) = 1) (i : ℕ) (z : ℤ) :
    MonoidAlgebra.single (C.τ₀ ^ (-z)) (1 : K) * cyclicCharAvg (p ^ m) C.g₀ (ρ ^ i) *
        MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) =
      cyclicCharAvg (p ^ m) C.g₀
        (ρ ^ (i * ((t ^ (-z) : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val)) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r C.hp.ne_zero⟩
  let N := p ^ m
  have hN : 1 ≤ N := Nat.one_le_pow m p C.hp.pos
  let u : ℕ := ((t ^ z : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val
  let v : ℕ := ((t ^ (-z) : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val
  have huv_mod : (u * v) % N = 1 % N := by
    have hzmod : ((u * v : ℕ) : ZMod (p ^ r)) = (1 : ℕ) := by
      push_cast; dsimp [u, v]
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← Units.val_mul, zpow_neg,
        mul_inv_cancel]; rfl
    exact Nat.ModEq.of_dvd (pow_dvd_pow p C.hm)
      ((ZMod.natCast_eq_natCast_iff (u * v) 1 (p ^ r)).mp hzmod)
  have hc₁ : (ρ ^ i) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hρ, one_pow]
  have hc₂ : (ρ ^ (i * v)) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hρ, one_pow]
  rw [cyclicCharAvg_eq_sum_range hN C.hg_pow hc₁, cyclicCharAvg_eq_sum_range hN C.hg_pow hc₂,
    mul_smul_comm, smul_mul_assoc]
  refine congrArg (fun x : MonoidAlgebra K G ↦ (N : K)⁻¹ • x) ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  have hinv : ∀ (a b j : ℕ), (a * b) % N = 1 % N → j < N → (b * ((a * j) % N)) % N = j :=
    fun a b j hab hj ↦ by
      calc (b * ((a * j) % N)) % N = ((a * b) * j) % N := by rw [Nat.mul_mod_mod]; ring_nf
        _ = (((a * b) % N) * (j % N)) % N := Nat.mul_mod (a * b) j N
        _ = (1 * j) % N := by rw [hab, ← Nat.mul_mod]
        _ = j := by rw [one_mul, Nat.mod_eq_of_lt hj]
  have hv_u : (v * u) % N = 1 % N := by rw [mul_comm]; exact huv_mod
  refine Finset.sum_bij (fun j _ ↦ (u * j) % N)
    (fun j _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by
      rw [Finset.mem_range] at hj₁ hj₂
      rw [← hinv u v j₁ huv_mod hj₁, ← hinv u v j₂ huv_mod hj₂, heq])
    (fun k hk ↦ by
      rw [Finset.mem_range] at hk
      exact ⟨(v * k) % N, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hinv v u k hv_u hk⟩)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [mul_smul_comm, smul_mul_assoc, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, one_mul, mul_one, C.hconj z j,
        pow_eq_pow_of_mod_eq C.hg_pow (Nat.mod_mod _ _).symm]
      have hc_eq : (ρ ^ i) ^ j = (ρ ^ (i * v)) ^ ((u * j) % N) := by
        calc (ρ ^ i) ^ j = (ρ ^ i) ^ ((v * ((u * j) % N)) % N) := by rw [hinv u v j huv_mod hj]
          _ = (ρ ^ i) ^ (v * ((u * j) % N)) := pow_eq_pow_of_mod_eq hc₁ (Nat.mod_mod _ _)
          _ = (ρ ^ (i * v)) ^ ((u * j) % N) := by rw [← pow_mul, ← pow_mul, mul_assoc]
      rw [hc_eq])

private theorem SemidirectCtx.commute_stratum_avg {K G : Type*} [Field K] [Group G] {p r m s : ℕ}
    {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t) (hs : 1 ≤ s) (hsm : s ≤ m)
    {ρ : K} (hρ : ρ ^ (p ^ s) = 1) (β : K) (l i : ℕ) :
    Commute (cyclicCharAvg (p ^ (r - s)) (C.τ₀ ^ (p ^ (s - 1) * (p - 1))) (β ^ l))
      (cyclicCharAvg (p ^ m) C.g₀ (ρ ^ i)) := by
  have hsr : s ≤ r := le_trans hsm C.hm
  rw [cyclicCharAvg_def]
  refine Commute.smul_left (Commute.sum_left _ _ _ fun j _ ↦ Commute.smul_left ?_ _) _
  rw [Commute, SemiconjBy, ← pow_mul, ← zpow_natCast C.τ₀]
  let n : ℤ := ((p ^ (s - 1) * (p - 1) * j : ℕ) : ℤ)
  have hconj := C.conj_avg (pow_root_prime_pow_of_le hsm hρ) i (-n)
  rw [neg_neg] at hconj
  have hu1 : ZMod.unitsMap (pow_dvd_pow p hsr) (t ^ n) = 1 := by
    have hn : n = ((p ^ (s - 1) * (p - 1) * j : ℕ) : ℤ) := rfl
    rw [hn, zpow_natCast, pow_mul, map_pow, unitsMap_pow_stratum_eq_one C.hp hs hsr t, one_pow]
  rw [pow_val_units_eq_of_unitsMap_eq_one C.hp hsr hu1 hρ i] at hconj
  calc
    MonoidAlgebra.single (C.τ₀ ^ n) (1 : K) * cyclicCharAvg (p ^ m) C.g₀ (ρ ^ i)
      = (MonoidAlgebra.single (C.τ₀ ^ n) (1 : K) * cyclicCharAvg (p ^ m) C.g₀ (ρ ^ i) *
          MonoidAlgebra.single (C.τ₀ ^ (-n)) (1 : K)) *
          MonoidAlgebra.single (C.τ₀ ^ n) (1 : K) := by
        rw [mul_assoc _ (MonoidAlgebra.single (C.τ₀ ^ (-n)) (1 : K)),
          single_zpow_mul_single_zpow, neg_add_cancel, zpow_zero, ← MonoidAlgebra.one_def, mul_one]
    _ = _ := by rw [hconj]

private theorem commute_single_zpow_cyclicCharAvg_pow {K G : Type*} [Field K] [Group G]
    (τ₀ : G) (N d : ℕ) (c : K) (z : ℤ) :
    Commute (MonoidAlgebra.single (τ₀ ^ z) (1 : K)) (cyclicCharAvg N (τ₀ ^ d) c) := by
  rw [cyclicCharAvg_def]
  refine Commute.smul_right (Commute.sum_right _ _ _ fun j _ ↦ Commute.smul_right ?_ _) _
  rw [Commute, SemiconjBy, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    one_mul, ← pow_mul]
  exact congrArg (fun g ↦ MonoidAlgebra.single g (1 : K))
    (Commute.zpow_left (Commute.pow_right (Commute.refl τ₀) _) z)

private noncomputable def ctxMatUnit {K G : Type*} [Field K] [Group G] {p r m : ℕ}
    {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t)
    (s : ℕ) (ρ β : K) (l : ℕ) (i j : Fin (stratumDim p s)) : MonoidAlgebra K G :=
  MonoidAlgebra.single (C.τ₀ ^ (-(i.1 : ℤ))) (1 : K) *
    (cyclicCharAvg (p ^ (r - s)) (C.τ₀ ^ (p ^ (s - 1) * (p - 1))) (β ^ l) *
      cyclicCharAvg (p ^ m) C.g₀ ρ) *
    MonoidAlgebra.single (C.τ₀ ^ (j.1 : ℤ)) (1 : K)

private noncomputable def ctxOneD {K G : Type*} [Field K] [Group G] {p r m : ℕ}
    {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t) (ζ : K) (l : ℕ) : MonoidAlgebra K G :=
  cyclicCharAvg (unitOrder p r) C.τ₀ (ζ ^ l) * cyclicCharAvg (p ^ m) C.g₀ (1 : K)

private theorem ctxMatUnit_ne_zero {K G : Type*} [Field K] [CharZero K] [Group G] {p r m s : ℕ}
    {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t) (hs : 1 ≤ s) (hsm : s ≤ m)
    {ρ β : K} (hρ : ρ ^ (p ^ s) = 1) (hβ : β ^ (p ^ (r - s)) = 1)
    (l : ℕ) (i j : Fin (stratumDim p s)) : ctxMatUnit C s ρ β l i j ≠ 0 := by
  have hsr : s ≤ r := le_trans hsm C.hm
  apply single_mul_mul_single_ne_zero
  have hcβ : (β ^ l) ^ (p ^ (r - s)) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hβ, one_pow]
  refine cyclicCharAvg_mul_ne_zero (Nat.one_le_pow _ p C.hp.pos) (Nat.one_le_pow _ p C.hp.pos)
    ((C.hτ_stratum_ord hs hsr _).mpr dvd_rfl) C.hg_pow
    (fun k hk ↦ (C.hτ_stratum_ord hs hsr k).mp hk) (fun k hk ↦ (C.hg_ord k).mp hk)
    (fun a b hab ↦ ?_) hcβ (pow_root_prime_pow_of_le hsm hρ)
  rw [← pow_mul] at hab ⊢; exact C.hdisj _ b hab

private theorem ctxOneD_ne_zero {K G : Type*} [Field K] [CharZero K] [Group G] {p r m : ℕ}
    {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t)
    {ζ : K} (hζ : ζ ^ unitOrder p r = 1) (l : ℕ) : ctxOneD C ζ l ≠ 0 := by
  have hpos : 1 ≤ unitOrder p r := by
    rw [unitOrder_def]; exact Nat.mul_pos (pow_pos C.hp.pos _) (Nat.sub_pos_of_lt C.hp.one_lt)
  have hcζ : (ζ ^ l) ^ unitOrder p r = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  exact cyclicCharAvg_mul_ne_zero hpos (Nat.one_le_pow _ p C.hp.pos) C.hτ_pow C.hg_pow
    (fun k hk ↦ (C.hτ_ord k).mp hk) (fun k hk ↦ (C.hg_ord k).mp hk) C.hdisj hcζ (one_pow _)

private theorem ctxMatUnit_mul_sameStratum {K G : Type*} [Field K] [CharZero K] [Group G]
    {p r m s : ℕ} {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t)
    (hs : 1 ≤ s) (hsm : s ≤ m) {ρ β : K}
    (hρ : IsPrimitiveRoot ρ (p ^ s)) (hβ : IsPrimitiveRoot β (p ^ (r - s)))
    {l₁ l₂ : ℕ} (hl₁ : l₁ < p ^ (r - s)) (hl₂ : l₂ < p ^ (r - s))
    (i j k n : Fin (stratumDim p s)) :
    ctxMatUnit C s ρ β l₁ i j * ctxMatUnit C s ρ β l₂ k n =
      if l₁ = l₂ ∧ j = k then ctxMatUnit C s ρ β l₁ i n else 0 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r C.hp.ne_zero⟩
  have hsr : s ≤ r := le_trans hsm C.hm
  let z : ℤ := (j.1 : ℤ) - (k.1 : ℤ)
  let T₁ := cyclicCharAvg (p ^ (r - s)) (C.τ₀ ^ (p ^ (s - 1) * (p - 1))) (β ^ l₁)
  let T₂ := cyclicCharAvg (p ^ (r - s)) (C.τ₀ ^ (p ^ (s - 1) * (p - 1))) (β ^ l₂)
  let E₁ := cyclicCharAvg (p ^ m) C.g₀ ρ
  let v := ((t ^ z : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val
  have hρ_m : ρ ^ (p ^ m) = 1 := pow_root_prime_pow_of_le hsm hρ.pow_eq_one
  have hτ_comm := commute_single_zpow_cyclicCharAvg_pow C.τ₀ (p ^ (r - s))
    (p ^ (s - 1) * (p - 1)) (β ^ l₂) z
  have hTE_comm : Commute T₂ E₁ := by
    simpa [T₂, E₁] using C.commute_stratum_avg hs hsm hρ.pow_eq_one β l₂ 1
  have hconj : MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) * E₁ =
      cyclicCharAvg (p ^ m) C.g₀ (ρ ^ v) * MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) := by
    have hc := C.conj_avg hρ_m 1 (-z)
    rw [neg_neg, pow_one, one_mul] at hc
    calc MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) * E₁
        = (MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) * E₁ *
            MonoidAlgebra.single (C.τ₀ ^ (-z)) (1 : K)) *
            MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) := by
          rw [mul_assoc _ (MonoidAlgebra.single (C.τ₀ ^ (-z)) (1 : K)),
            single_zpow_mul_single_zpow, neg_add_cancel, zpow_zero,
            ← MonoidAlgebra.one_def, mul_one]
      _ = _ := by rw [hc]
  have hmid : (T₁ * E₁) * MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) * (T₂ * E₁) =
      (T₁ * T₂) * (E₁ * cyclicCharAvg (p ^ m) C.g₀ (ρ ^ v)) *
        MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) := by
    calc (T₁ * E₁) * MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) * (T₂ * E₁)
        = T₁ * E₁ * (MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) * T₂) * E₁ := by simp only [mul_assoc]
      _ = T₁ * (E₁ * T₂) * (MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) * E₁) := by
          dsimp only [T₂]; rw [hτ_comm.eq]; simp only [mul_assoc]
      _ = T₁ * (T₂ * E₁) * (cyclicCharAvg (p ^ m) C.g₀ (ρ ^ v) *
            MonoidAlgebra.single (C.τ₀ ^ z) (1 : K)) := by rw [hTE_comm.symm.eq, hconj]
      _ = _ := by simp only [mul_assoc]
  have hprod : ctxMatUnit C s ρ β l₁ i j * ctxMatUnit C s ρ β l₂ k n =
      MonoidAlgebra.single (C.τ₀ ^ (-(i.1 : ℤ))) (1 : K) *
        ((T₁ * E₁) * MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) * (T₂ * E₁)) *
        MonoidAlgebra.single (C.τ₀ ^ (n.1 : ℤ)) (1 : K) := by
    change (MonoidAlgebra.single _ _ * (T₁ * E₁) * MonoidAlgebra.single _ _) *
      (MonoidAlgebra.single _ _ * (T₂ * E₁) * MonoidAlgebra.single _ _) = _
    calc _ = MonoidAlgebra.single (C.τ₀ ^ (-(i.1 : ℤ))) (1 : K) * ((T₁ * E₁) *
              (MonoidAlgebra.single (C.τ₀ ^ (j.1 : ℤ)) (1 : K) *
                MonoidAlgebra.single (C.τ₀ ^ (-(k.1 : ℤ))) (1 : K)) * (T₂ * E₁)) *
              MonoidAlgebra.single (C.τ₀ ^ (n.1 : ℤ)) (1 : K) := by simp only [mul_assoc]
      _ = _ := by rw [single_zpow_mul_single_zpow, ← sub_eq_add_neg]
  rw [hprod, hmid]
  split_ifs with hcond
  · rcases hcond with ⟨rfl, rfl⟩
    have hz0 : z = 0 := sub_self _
    have hv1 : ρ ^ v = ρ := by
      have : Fact (1 < p ^ r) := ⟨one_lt_pow₀ C.hp.one_lt (by omega)⟩
      have hv_eq : v = 1 := by dsimp [v]; rw [hz0, zpow_zero, Units.val_one, ZMod.val_one]
      rw [hv_eq, pow_one]
    have hE : E₁ * cyclicCharAvg (p ^ m) C.g₀ (ρ ^ v) = E₁ := by
      rw [hv1]; exact cyclicCharAvg_mul_eq_self (Nat.one_le_pow _ p C.hp.pos) C.hg_pow hρ_m
    have hc₁ : (β ^ l₁) ^ (p ^ (r - s)) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hβ.pow_eq_one, one_pow]
    have hT := cyclicCharAvg_mul_eq_self (Nat.one_le_pow _ p C.hp.pos)
      ((C.hτ_stratum_ord hs hsr _).mpr dvd_rfl) hc₁
    rw [hE, hT, hz0, zpow_zero, ← MonoidAlgebra.one_def, mul_one]; rfl
  · by_cases hjk : j = k
    · subst hjk
      have hc₁ : (β ^ l₁) ^ (p ^ (r - s)) = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hβ.pow_eq_one, one_pow]
      have hc₂ : (β ^ l₂) ^ (p ^ (r - s)) = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hβ.pow_eq_one, one_pow]
      have hT0 := cyclicCharAvg_mul_eq_zero_of_ne (Nat.one_le_pow _ p C.hp.pos)
        ((C.hτ_stratum_ord hs hsr _).mpr dvd_rfl) hc₁ hc₂
        (fun h ↦ (fun hl ↦ hcond ⟨hl, rfl⟩) (hβ.pow_inj hl₁ hl₂ h))
      change T₁ * T₂ = 0 at hT0
      rw [hT0]; simp
    · have hdim : stratumDim p s = unitOrder p s := by rw [stratumDim_of_pos p hs, unitOrder_def]
      have hndvd : ¬ ((unitOrder p s : ℤ) ∣ z) := fun ⟨q, hq⟩ ↦ by
        have hj_lt : j.1 < unitOrder p s := hdim ▸ j.2
        have hk_lt : k.1 < unitOrder p s := hdim ▸ k.2
        have hord_pos : (0 : ℤ) < unitOrder p s := by omega
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq
        exact hjk (Fin.ext (by dsimp [z] at hq; omega))
      have hρ_ne : ρ ≠ ρ ^ v := fun heq ↦
        hndvd ((root_pow_val_zpow_eq_self_iff C.hp hs hsr C.ht hρ z).mp heq.symm)
      have hE0 := cyclicCharAvg_mul_eq_zero_of_ne (Nat.one_le_pow _ p C.hp.pos) C.hg_pow hρ_m
        (by rw [← pow_mul, mul_comm, pow_mul, hρ_m, one_pow]) hρ_ne
      rw [hE0]; simp

private theorem ctx_mul_of_ne_stratum {K G : Type*} [Field K] [Group G]
    {p r m s₁ s₂ : ℕ} {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t)
    (hs₁ : s₁ ≤ m) (hs₂ : s₂ ≤ m) (hne : s₁ ≠ s₂)
    {ρ₁ ρ₂ : K} (hρ₁ : IsPrimitiveRoot ρ₁ (p ^ s₁)) (hρ₂ : IsPrimitiveRoot ρ₂ (p ^ s₂)) (z : ℤ) :
    cyclicCharAvg (p ^ m) C.g₀ ρ₁ * MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) *
      cyclicCharAvg (p ^ m) C.g₀ ρ₂ = 0 := by
  have hρ₁_m := pow_root_prime_pow_of_le hs₁ hρ₁.pow_eq_one
  have hρ₂_m := pow_root_prime_pow_of_le hs₂ hρ₂.pow_eq_one
  have hconj := C.conj_avg hρ₁_m 1 z
  rw [pow_one, one_mul] at hconj
  have hshift : cyclicCharAvg (p ^ m) C.g₀ ρ₁ * MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) =
      MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) *
        cyclicCharAvg (p ^ m) C.g₀ (ρ₁ ^ ((t ^ (-z) : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val) := by
    calc _ = (MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) *
              MonoidAlgebra.single (C.τ₀ ^ (-z)) (1 : K)) *
              cyclicCharAvg (p ^ m) C.g₀ ρ₁ * MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) := by
            rw [single_zpow_mul_inv, one_mul]
      _ = MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) *
            (MonoidAlgebra.single (C.τ₀ ^ (-z)) (1 : K) * cyclicCharAvg (p ^ m) C.g₀ ρ₁ *
              MonoidAlgebra.single (C.τ₀ ^ z) (1 : K)) := by simp only [mul_assoc]
      _ = _ := by rw [hconj]
  rw [hshift, mul_assoc]
  have hne_root : ρ₁ ^ ((t ^ (-z) : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val ≠ ρ₂ := by
    simpa using root_pow_ne_of_ne_stratum C.hp hne hρ₁ hρ₂
      (coprime_val_units_prime_pow C.hp C.hr (t ^ (-z))) (Nat.coprime_one_left _)
  rw [cyclicCharAvg_mul_eq_zero_of_ne (Nat.one_le_pow _ p C.hp.pos) C.hg_pow
    (by rw [← pow_mul, mul_comm, pow_mul, hρ₁_m, one_pow]) hρ₂_m hne_root, mul_zero]

private theorem ctx_mul_avg_mul_of_ne_stratum {K G : Type*} [Field K] [Group G]
    {p r m s₁ s₂ : ℕ} {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t)
    (hs₁ : s₁ ≤ m) (hs₂ : s₂ ≤ m) (hne : s₁ ≠ s₂)
    {ρ₁ ρ₂ : K} (hρ₁ : IsPrimitiveRoot ρ₁ (p ^ s₁)) (hρ₂ : IsPrimitiveRoot ρ₂ (p ^ s₂))
    (N d : ℕ) (c : K) (z : ℤ) :
    cyclicCharAvg (p ^ m) C.g₀ ρ₁ * MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) *
      cyclicCharAvg N (C.τ₀ ^ d) c * cyclicCharAvg (p ^ m) C.g₀ ρ₂ = 0 := by
  rw [cyclicCharAvg_def N (C.τ₀ ^ d) c]
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun q _ ↦ ?_)
  rw [mul_smul_comm, smul_mul_assoc, mul_assoc (cyclicCharAvg _ _ _), ← pow_mul,
    ← zpow_natCast C.τ₀, single_zpow_mul_single_zpow]
  exact smul_eq_zero_of_right _ (ctx_mul_of_ne_stratum C hs₁ hs₂ hne hρ₁ hρ₂ _)

private theorem ctxMatUnit_mul_of_ne_stratum {K G : Type*} [Field K] [Group G]
    {p r m s₁ s₂ : ℕ} {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t)
    (hs₁ : s₁ ≤ m) (hs₂ : s₂ ≤ m) (hne : s₁ ≠ s₂)
    {ρ₁ β₁ ρ₂ β₂ : K} (hρ₁ : IsPrimitiveRoot ρ₁ (p ^ s₁)) (hρ₂ : IsPrimitiveRoot ρ₂ (p ^ s₂))
    (l₁ l₂ : ℕ) (i j : Fin (stratumDim p s₁)) (k n : Fin (stratumDim p s₂)) :
    ctxMatUnit C s₁ ρ₁ β₁ l₁ i j * ctxMatUnit C s₂ ρ₂ β₂ l₂ k n = 0 := by
  rw [ctxMatUnit, ctxMatUnit]
  calc
    (MonoidAlgebra.single (C.τ₀ ^ (-(i.1 : ℤ))) (1 : K) *
        (cyclicCharAvg (p ^ (r - s₁)) (C.τ₀ ^ (p ^ (s₁ - 1) * (p - 1))) (β₁ ^ l₁) *
          cyclicCharAvg (p ^ m) C.g₀ ρ₁) *
        MonoidAlgebra.single (C.τ₀ ^ (j.1 : ℤ)) (1 : K)) *
      (MonoidAlgebra.single (C.τ₀ ^ (-(k.1 : ℤ))) (1 : K) *
        (cyclicCharAvg (p ^ (r - s₂)) (C.τ₀ ^ (p ^ (s₂ - 1) * (p - 1))) (β₂ ^ l₂) *
          cyclicCharAvg (p ^ m) C.g₀ ρ₂) *
        MonoidAlgebra.single (C.τ₀ ^ (n.1 : ℤ)) (1 : K))
      = (MonoidAlgebra.single (C.τ₀ ^ (-(i.1 : ℤ))) (1 : K) *
          cyclicCharAvg (p ^ (r - s₁)) (C.τ₀ ^ (p ^ (s₁ - 1) * (p - 1))) (β₁ ^ l₁)) *
        (cyclicCharAvg (p ^ m) C.g₀ ρ₁ *
          (MonoidAlgebra.single (C.τ₀ ^ (j.1 : ℤ)) (1 : K) *
            MonoidAlgebra.single (C.τ₀ ^ (-(k.1 : ℤ))) (1 : K)) *
          cyclicCharAvg (p ^ (r - s₂)) (C.τ₀ ^ (p ^ (s₂ - 1) * (p - 1))) (β₂ ^ l₂) *
          cyclicCharAvg (p ^ m) C.g₀ ρ₂) *
        MonoidAlgebra.single (C.τ₀ ^ (n.1 : ℤ)) (1 : K) := by simp only [mul_assoc]
    _ = 0 := by
      rw [single_zpow_mul_single_zpow, ← sub_eq_add_neg,
        ctx_mul_avg_mul_of_ne_stratum C hs₁ hs₂ hne hρ₁ hρ₂]; simp

private theorem ctxOneD_mul_ctxOneD {K G : Type*} [Field K] [CharZero K] [Group G] {p r m : ℕ}
    {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (unitOrder p r))
    {l₁ l₂ : ℕ} (hl₁ : l₁ < unitOrder p r) (hl₂ : l₂ < unitOrder p r) :
    ctxOneD C ζ l₁ * ctxOneD C ζ l₂ = if l₁ = l₂ then ctxOneD C ζ l₁ else 0 := by
  have hpos : 1 ≤ unitOrder p r := by
    rw [unitOrder_def]; exact Nat.mul_pos (pow_pos C.hp.pos _) (Nat.sub_pos_of_lt C.hp.one_lt)
  have hcomm_τ : ∀ z : ℤ, Commute (MonoidAlgebra.single (C.τ₀ ^ z) (1 : K))
      (cyclicCharAvg (p ^ m) C.g₀ (1 : K)) := fun z ↦ by
    have hconj := C.conj_avg (one_pow (p ^ m) : (1 : K) ^ (p ^ m) = 1) 1 (-z)
    simp only [neg_neg, one_pow] at hconj
    rw [Commute, SemiconjBy]
    calc MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) * cyclicCharAvg (p ^ m) C.g₀ (1 : K)
        = (MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) * cyclicCharAvg (p ^ m) C.g₀ (1 : K) *
            MonoidAlgebra.single (C.τ₀ ^ (-z)) (1 : K)) *
            MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) := by
          rw [mul_assoc _ (MonoidAlgebra.single (C.τ₀ ^ (-z)) (1 : K)),
            single_zpow_mul_single_zpow, neg_add_cancel, zpow_zero,
            ← MonoidAlgebra.one_def, mul_one]
      _ = _ := by rw [hconj]
  have hcomm : Commute (cyclicCharAvg (unitOrder p r) C.τ₀ (ζ ^ l₂))
      (cyclicCharAvg (p ^ m) C.g₀ (1 : K)) := by
    rw [cyclicCharAvg_def]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun j _ ↦ Commute.smul_left ?_ _) _
    rw [← zpow_natCast C.τ₀]; exact hcomm_τ (j : ℤ)
  have hE := cyclicCharAvg_mul_eq_self (Nat.one_le_pow _ p C.hp.pos) C.hg_pow
    (c := (1 : K)) (one_pow _)
  have hc₁ : (ζ ^ l₁) ^ unitOrder p r = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hc₂ : (ζ ^ l₂) ^ unitOrder p r = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hassoc : ctxOneD C ζ l₁ * ctxOneD C ζ l₂ =
      (cyclicCharAvg (unitOrder p r) C.τ₀ (ζ ^ l₁) *
        cyclicCharAvg (unitOrder p r) C.τ₀ (ζ ^ l₂)) *
        cyclicCharAvg (p ^ m) C.g₀ (1 : K) := by
    rw [ctxOneD, ctxOneD]
    calc
      (cyclicCharAvg (unitOrder p r) C.τ₀ (ζ ^ l₁) * cyclicCharAvg (p ^ m) C.g₀ (1 : K)) *
        (cyclicCharAvg (unitOrder p r) C.τ₀ (ζ ^ l₂) * cyclicCharAvg (p ^ m) C.g₀ (1 : K))
        = cyclicCharAvg (unitOrder p r) C.τ₀ (ζ ^ l₁) *
            (cyclicCharAvg (p ^ m) C.g₀ (1 : K) * cyclicCharAvg (unitOrder p r) C.τ₀ (ζ ^ l₂)) *
            cyclicCharAvg (p ^ m) C.g₀ (1 : K) := by simp only [mul_assoc]
      _ = (cyclicCharAvg (unitOrder p r) C.τ₀ (ζ ^ l₁) *
            cyclicCharAvg (unitOrder p r) C.τ₀ (ζ ^ l₂)) *
            (cyclicCharAvg (p ^ m) C.g₀ (1 : K) * cyclicCharAvg (p ^ m) C.g₀ (1 : K)) := by
          rw [hcomm.symm.eq]; simp only [mul_assoc]
      _ = _ := by rw [hE]
  rw [hassoc]
  split_ifs with heq
  · subst heq; rw [cyclicCharAvg_mul_eq_self hpos C.hτ_pow hc₁]; rfl
  · rw [cyclicCharAvg_mul_eq_zero_of_ne hpos C.hτ_pow hc₁ hc₂ (fun h ↦ heq (hζ.pow_inj hl₁ hl₂ h)),
      zero_mul]

private theorem ctxOneD_mul_ctxMatUnit {K G : Type*} [Field K] [Group G]
    {p r m s : ℕ} {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t)
    (hs : 1 ≤ s) (hsm : s ≤ m) {ζ ρ β : K} (hρ : IsPrimitiveRoot ρ (p ^ s))
    (l₀ l : ℕ) (i j : Fin (stratumDim p s)) : ctxOneD C ζ l₀ * ctxMatUnit C s ρ β l i j = 0 := by
  have h1 : IsPrimitiveRoot (1 : K) (p ^ 0) := by simp
  rw [ctxOneD, ctxMatUnit]
  calc
    (cyclicCharAvg (unitOrder p r) C.τ₀ (ζ ^ l₀) * cyclicCharAvg (p ^ m) C.g₀ (1 : K)) *
      (MonoidAlgebra.single (C.τ₀ ^ (-(i.1 : ℤ))) (1 : K) *
        (cyclicCharAvg (p ^ (r - s)) (C.τ₀ ^ (p ^ (s - 1) * (p - 1))) (β ^ l) *
          cyclicCharAvg (p ^ m) C.g₀ ρ) *
        MonoidAlgebra.single (C.τ₀ ^ (j.1 : ℤ)) (1 : K))
      = cyclicCharAvg (unitOrder p r) C.τ₀ (ζ ^ l₀) *
          (cyclicCharAvg (p ^ m) C.g₀ (1 : K) *
            MonoidAlgebra.single (C.τ₀ ^ (-(i.1 : ℤ))) (1 : K) *
            cyclicCharAvg (p ^ (r - s)) (C.τ₀ ^ (p ^ (s - 1) * (p - 1))) (β ^ l) *
            cyclicCharAvg (p ^ m) C.g₀ ρ) *
          MonoidAlgebra.single (C.τ₀ ^ (j.1 : ℤ)) (1 : K) := by simp only [mul_assoc]
    _ = 0 := by
      rw [ctx_mul_avg_mul_of_ne_stratum C (Nat.zero_le m) hsm (by omega : 0 ≠ s) h1 hρ]; simp

private theorem ctxMatUnit_mul_ctxOneD {K G : Type*} [Field K] [Group G]
    {p r m s : ℕ} {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t)
    (hs : 1 ≤ s) (hsm : s ≤ m) {ζ ρ β : K} (hρ : IsPrimitiveRoot ρ (p ^ s))
    (l l₀ : ℕ) (i j : Fin (stratumDim p s)) : ctxMatUnit C s ρ β l i j * ctxOneD C ζ l₀ = 0 := by
  have h1 : IsPrimitiveRoot (1 : K) (p ^ 0) := by simp
  rw [ctxOneD, ctxMatUnit, show cyclicCharAvg (unitOrder p r) C.τ₀ (ζ ^ l₀) =
    cyclicCharAvg (unitOrder p r) (C.τ₀ ^ 1) (ζ ^ l₀) by simp]
  calc
    (MonoidAlgebra.single (C.τ₀ ^ (-(i.1 : ℤ))) (1 : K) *
        (cyclicCharAvg (p ^ (r - s)) (C.τ₀ ^ (p ^ (s - 1) * (p - 1))) (β ^ l) *
          cyclicCharAvg (p ^ m) C.g₀ ρ) *
        MonoidAlgebra.single (C.τ₀ ^ (j.1 : ℤ)) (1 : K)) *
      (cyclicCharAvg (unitOrder p r) (C.τ₀ ^ 1) (ζ ^ l₀) * cyclicCharAvg (p ^ m) C.g₀ (1 : K))
      = (MonoidAlgebra.single (C.τ₀ ^ (-(i.1 : ℤ))) (1 : K) *
          cyclicCharAvg (p ^ (r - s)) (C.τ₀ ^ (p ^ (s - 1) * (p - 1))) (β ^ l)) *
        (cyclicCharAvg (p ^ m) C.g₀ ρ * MonoidAlgebra.single (C.τ₀ ^ (j.1 : ℤ)) (1 : K) *
          cyclicCharAvg (unitOrder p r) (C.τ₀ ^ 1) (ζ ^ l₀) *
          cyclicCharAvg (p ^ m) C.g₀ (1 : K)) := by simp only [mul_assoc]
    _ = 0 := by
      rw [ctx_mul_avg_mul_of_ne_stratum C hsm (Nat.zero_le m) (by omega : s ≠ 0) hρ h1]; simp

private abbrev WedderburnIdx (p r m : ℕ) : Type :=
  Fin (unitOrder p r) ⊕
    (s : Fin m) × (Fin (p ^ (r - (s.1 + 1))) ×
      Fin (stratumDim p (s.1 + 1)) × Fin (stratumDim p (s.1 + 1)))

private theorem geom_sum_nat {p : ℕ} (hp : 1 ≤ p) :
    ∀ n : ℕ, (∑ k ∈ Finset.range n, p ^ k) * (p - 1) = p ^ n - 1
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, add_mul, geom_sum_nat hp n, pow_succ]
      have hk1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp
      have hk2 : 1 ≤ p ^ n * p := Nat.mul_pos hk1 hp
      zify [hp, hk1, hk2]; ring

private theorem card_wedderburnIdx {p r m : ℕ} (hp : 3 ≤ p) (hr : 1 ≤ r) (hm : m ≤ r) :
    Fintype.card (WedderburnIdx p r m) = p ^ m * unitOrder p r := by
  have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  have hterm : ∀ s : Fin m, Fintype.card (Fin (p ^ (r - (s.1 + 1))) ×
      Fin (stratumDim p (s.1 + 1)) × Fin (stratumDim p (s.1 + 1))) =
      unitOrder p r * (p ^ s.1 * (p - 1)) := fun s ↦ by
    simp only [Fintype.card_prod, Fintype.card_fin, stratumDim_of_pos p (by omega : 1 ≤ s.1 + 1),
      add_tsub_cancel_right, unitOrder_def]
    calc p ^ (r - (s.1 + 1)) * (p ^ s.1 * (p - 1) * (p ^ s.1 * (p - 1)))
        = (p ^ (r - (s.1 + 1)) * p ^ s.1) * (p - 1) * (p ^ s.1 * (p - 1)) := by ring
      _ = p ^ (r - 1) * (p - 1) * (p ^ s.1 * (p - 1)) := by
          rw [← pow_add, show (r - (s.1 + 1)) + s.1 = r - 1 by omega]
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ p ^ k * (p - 1)) m,
    ← Finset.sum_mul, geom_sum_nat (by omega : 1 ≤ p) m]
  calc unitOrder p r + unitOrder p r * (p ^ m - 1)
      = unitOrder p r * (1 + (p ^ m - 1)) := by ring
    _ = p ^ m * unitOrder p r := by rw [Nat.add_sub_cancel' h1, mul_comm]

private noncomputable def wedderburnFamily {K G : Type*} [Field K] [Group G] {p r m : ℕ}
    {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t) (ζ : K) (ρ β : ℕ → K) :
    WedderburnIdx p r m → MonoidAlgebra K G
  | Sum.inl l => ctxOneD C ζ l.1
  | Sum.inr ⟨s, l, i, j⟩ => ctxMatUnit C (s.1 + 1) (ρ (s.1 + 1)) (β (s.1 + 1)) l.1 i j

private theorem wedderburnFamily_linearIndependent {K G : Type*} [Field K] [CharZero K] [Group G]
    {p r m : ℕ} {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t)
    {ζ : K} {ρ β : ℕ → K} (hζ : IsPrimitiveRoot ζ (unitOrder p r))
    (hρ : ∀ s, 1 ≤ s → s ≤ m → IsPrimitiveRoot (ρ s) (p ^ s))
    (hβ : ∀ s, 1 ≤ s → s ≤ m → IsPrimitiveRoot (β s) (p ^ (r - s))) :
    LinearIndependent K (wedderburnFamily C ζ ρ β) := by
  classical
  rw [linearIndependent_iff']
  intro S c hsum x hx
  have hzero_mul : ∀ a b : MonoidAlgebra K G,
      ∑ y ∈ S, c y • (a * wedderburnFamily C ζ ρ β y * b) = 0 := fun a b ↦ by
    calc ∑ y ∈ S, c y • (a * wedderburnFamily C ζ ρ β y * b)
        = a * (∑ y ∈ S, c y • wedderburnFamily C ζ ρ β y) * b := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ ↦ by rw [mul_smul_comm, smul_mul_assoc]
      _ = 0 := by rw [hsum, mul_zero, zero_mul]
  rcases x with l | ⟨s, l, i, j⟩
  · have hspec := hzero_mul (ctxOneD C ζ l.1) (ctxOneD C ζ l.1)
    have hterm : ∀ y ∈ S, c y • (ctxOneD C ζ l.1 * wedderburnFamily C ζ ρ β y * ctxOneD C ζ l.1) =
          if y = Sum.inl l then c (Sum.inl l) • ctxOneD C ζ l.1 else 0 := by
      intro y _; rcases y with l' | ⟨s', l', i', j'⟩
      · simp only [wedderburnFamily, Sum.inl.injEq]
        rw [ctxOneD_mul_ctxOneD C hζ l.2 l'.2]
        split_ifs with h1 h2 h2
        · subst h2; rw [ctxOneD_mul_ctxOneD C hζ l'.2 l'.2]; simp
        · exact False.elim (h2 (Fin.ext h1.symm))
        · exact False.elim (h1 (congrArg Fin.val h2.symm))
        · rw [zero_mul, smul_zero]
      · simp only [wedderburnFamily, reduceCtorEq, ↓reduceIte]
        rw [ctxOneD_mul_ctxMatUnit C (by omega) (by omega) (hρ _ (by omega) (by omega)),
          zero_mul, smul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S (Sum.inl l),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))] at hspec
    exact (smul_eq_zero.mp hspec).resolve_right (ctxOneD_ne_zero C hζ.pow_eq_one l.1)
  · have hs1 : 1 ≤ s.1 + 1 := by omega
    have hsm : s.1 + 1 ≤ m := by omega
    have hρs := hρ (s.1 + 1) hs1 hsm
    have hβs := hβ (s.1 + 1) hs1 hsm
    let leftU := ctxMatUnit C (s.1 + 1) (ρ (s.1 + 1)) (β (s.1 + 1)) l.1 i i
    let rightU := ctxMatUnit C (s.1 + 1) (ρ (s.1 + 1)) (β (s.1 + 1)) l.1 j j
    have hspec := hzero_mul leftU rightU
    have hterm : ∀ y ∈ S, c y • (leftU * wedderburnFamily C ζ ρ β y * rightU) =
          if y = Sum.inr ⟨s, l, i, j⟩ then
            c (Sum.inr ⟨s, l, i, j⟩) •
              ctxMatUnit C (s.1 + 1) (ρ (s.1 + 1)) (β (s.1 + 1)) l.1 i j
          else 0 := by
      intro y _; rcases y with l₀ | ⟨s', l', i', j'⟩
      · simp only [wedderburnFamily, reduceCtorEq, ↓reduceIte]
        rw [ctxMatUnit_mul_ctxOneD C hs1 hsm hρs, zero_mul, smul_zero]
      · by_cases hss' : s = s'
        · subst hss'
          simp only [wedderburnFamily, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and,
            Prod.mk.injEq]
          dsimp only [leftU, rightU]
          rw [ctxMatUnit_mul_sameStratum C hs1 hsm hρs hβs l.2 l'.2]
          by_cases hcond : l' = l ∧ i' = i ∧ j' = j
          · rcases hcond with ⟨rfl, rfl, rfl⟩
            simp only [and_self, ↓reduceIte]
            rw [ctxMatUnit_mul_sameStratum C hs1 hsm hρs hβs l'.2 l'.2]; simp
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hcond h))]
            split_ifs with h1
            · rw [ctxMatUnit_mul_sameStratum C hs1 hsm hρs hβs l.2 l.2]
              have hjne : j' ≠ j := fun hjj' ↦ hcond ⟨Fin.ext h1.1.symm, h1.2.symm, hjj'⟩
              rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hjne h.2)), smul_zero]
            · rw [zero_mul, smul_zero]
        · have hyne : (Sum.inr ⟨s', l', i', j'⟩ : WedderburnIdx p r m) ≠
              Sum.inr ⟨s, l, i, j⟩ := fun h ↦
            hss' (by injection h with h'; exact (Sigma.mk.inj_iff.mp h').1.symm)
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hyne h))]
          simp only [wedderburnFamily]; dsimp only [leftU]
          rw [ctxMatUnit_mul_of_ne_stratum C hsm (by omega) (fun h ↦ hss' (Fin.ext (by omega))) hρs
            (hρ _ (by omega) (by omega)), zero_mul, smul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S (Sum.inr ⟨s, l, i, j⟩),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))] at hspec
    exact (smul_eq_zero.mp hspec).resolve_right
      (ctxMatUnit_ne_zero C hs1 hsm hρs.pow_eq_one hβs.pow_eq_one l.1 i j)

private theorem wedderburnFamily_span_top {K G : Type*} [Field K] [CharZero K] [Group G]
    [Finite G] {p r m : ℕ} {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t)
    {ζ : K} {ρ β : ℕ → K} (hζ : IsPrimitiveRoot ζ (unitOrder p r))
    (hρ : ∀ s, 1 ≤ s → s ≤ m → IsPrimitiveRoot (ρ s) (p ^ s))
    (hβ : ∀ s, 1 ≤ s → s ≤ m → IsPrimitiveRoot (β s) (p ^ (r - s))) :
    Submodule.span K (Set.range (wedderburnFamily C ζ ρ β)) = ⊤ := by
  let _ : Fintype G := Fintype.ofFinite G
  have hp3 : 3 ≤ p := by have := C.hp.two_le; rcases C.hodd with ⟨k, hk⟩; omega
  have hpos : 0 < unitOrder p r := by
    rw [unitOrder_def]; exact Nat.mul_pos (pow_pos C.hp.pos _) (Nat.sub_pos_of_lt C.hp.one_lt)
  have : Nonempty (WedderburnIdx p r m) := ⟨Sum.inl ⟨0, hpos⟩⟩
  have hcard : Fintype.card (WedderburnIdx p r m) = Module.finrank K (MonoidAlgebra K G) := by
    rw [card_wedderburnIdx hp3 C.hr C.hm, Module.finrank_eq_card_basis (MonoidAlgebra.basis G K),
      ← Nat.card_eq_fintype_card, C.hcard]
  exact (wedderburnFamily_linearIndependent C hζ hρ hβ).span_eq_top_of_card_eq_finrank hcard

private theorem isPrimitiveIdempotent_of_corner_line {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {e : A} (hidem : IsIdempotentElem e) (hne : e ≠ 0)
    (hcorner : ∀ x : A, ∃ c : K, e * x * e = c • e) : TauCeti.IsPrimitiveIdempotent e := by
  apply TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq hidem hne
  intro f hf hef hfe; obtain ⟨c, hc⟩ := hcorner f
  have hfc : f = c • e := by rw [← hfe, ← hef, hc]
  have hsq : (c * c - c) • e = 0 := by
    have h1 : f * f = f := hf
    rw [hfc, smul_mul_smul_comm, hidem.eq] at h1; rw [sub_smul, h1, sub_self]
  have hcc : c * c - c = 0 := (smul_eq_zero.mp hsq).resolve_right hne
  rcases mul_eq_zero.mp (by linear_combination hcc : c * (c - 1) = 0) with rfl | h1
  · left; rw [hfc, zero_smul]
  · right; rw [sub_eq_zero.mp h1, one_smul] at hfc; exact hfc

private theorem ctxMatUnit_diag_isPrimitiveIdempotent {K G : Type*} [Field K] [CharZero K] [Group G]
    [Finite G] {p r m s : ℕ} {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t)
    {ζ : K} {ρ β : ℕ → K} (hζ : IsPrimitiveRoot ζ (unitOrder p r))
    (hρ : ∀ s', 1 ≤ s' → s' ≤ m → IsPrimitiveRoot (ρ s') (p ^ s'))
    (hβ : ∀ s', 1 ≤ s' → s' ≤ m → IsPrimitiveRoot (β s') (p ^ (r - s')))
    (hs : 1 ≤ s) (hsm : s ≤ m) {l : ℕ} (hl : l < p ^ (r - s)) (i : Fin (stratumDim p s)) :
    TauCeti.IsPrimitiveIdempotent (ctxMatUnit C s (ρ s) (β s) l i i) := by
  have hρs := hρ s hs hsm; have hβs := hβ s hs hsm
  let e := ctxMatUnit C s (ρ s) (β s) l i i
  apply isPrimitiveIdempotent_of_corner_line (K := K)
    (by change e * e = e; simpa [e] using ctxMatUnit_mul_sameStratum C hs hsm hρs hβs hl hl i i i i)
    (ctxMatUnit_ne_zero C hs hsm hρs.pow_eq_one hβs.pow_eq_one l i i)
  let S : Submodule K (MonoidAlgebra K G) :=
    { carrier := {x | ∃ c : K, e * x * e = c • e}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by rw [mul_add, add_mul, h₁, h₂, add_smul]⟩
      smul_mem' := fun r₀ _ ⟨c, hc⟩ ↦
        ⟨r₀ * c, by rw [mul_smul_comm, smul_mul_assoc, hc, smul_smul]⟩ }
  have hle : Submodule.span K (Set.range (wedderburnFamily C ζ ρ β)) ≤ S := by
    rw [Submodule.span_le]; rintro _ ⟨y, rfl⟩
    change ∃ c : K, e * wedderburnFamily C ζ ρ β y * e = c • e
    rcases y with l₀ | ⟨s', l', a, b⟩
    · refine ⟨0, ?_⟩; simp only [wedderburnFamily, zero_smul]
      rw [ctxMatUnit_mul_ctxOneD C hs hsm hρs, zero_mul]
    · by_cases hss' : s = s'.1 + 1
      · subst hss'; dsimp only [wedderburnFamily, e]
        rw [ctxMatUnit_mul_sameStratum C hs hsm hρs hβs hl l'.2]
        split_ifs
        · rw [ctxMatUnit_mul_sameStratum C hs hsm hρs hβs hl hl]
          split_ifs <;> [exact ⟨1, by rw [one_smul]⟩; exact ⟨0, by rw [zero_smul]⟩]
        · exact ⟨0, by rw [zero_mul, zero_smul]⟩
      · refine ⟨0, ?_⟩; dsimp only [wedderburnFamily, e]
        rw [ctxMatUnit_mul_of_ne_stratum C hsm (by omega) hss' hρs (hρ _ (by omega) (by omega)),
          zero_mul, zero_smul]
  rw [wedderburnFamily_span_top C hζ hρ hβ] at hle; exact fun x ↦ hle trivial

private theorem ctxOneD_isPrimitiveIdempotent {K G : Type*} [Field K] [CharZero K] [Group G]
    [Finite G] {p r m : ℕ} {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t)
    {ζ : K} {ρ β : ℕ → K} (hζ : IsPrimitiveRoot ζ (unitOrder p r))
    (hρ : ∀ s', 1 ≤ s' → s' ≤ m → IsPrimitiveRoot (ρ s') (p ^ s'))
    (hβ : ∀ s', 1 ≤ s' → s' ≤ m → IsPrimitiveRoot (β s') (p ^ (r - s')))
    {l : ℕ} (hl : l < unitOrder p r) : TauCeti.IsPrimitiveIdempotent (ctxOneD C ζ l) := by
  let e := ctxOneD C ζ l
  apply isPrimitiveIdempotent_of_corner_line (K := K)
    (by change e * e = e; simpa [e] using ctxOneD_mul_ctxOneD C hζ hl hl)
    (ctxOneD_ne_zero C hζ.pow_eq_one l)
  let S : Submodule K (MonoidAlgebra K G) :=
    { carrier := {x | ∃ c : K, e * x * e = c • e}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by rw [mul_add, add_mul, h₁, h₂, add_smul]⟩
      smul_mem' := fun r₀ _ ⟨c, hc⟩ ↦
        ⟨r₀ * c, by rw [mul_smul_comm, smul_mul_assoc, hc, smul_smul]⟩ }
  have hle : Submodule.span K (Set.range (wedderburnFamily C ζ ρ β)) ≤ S := by
    rw [Submodule.span_le]; rintro _ ⟨y, rfl⟩
    change ∃ c : K, e * wedderburnFamily C ζ ρ β y * e = c • e
    rcases y with l₀ | ⟨s', l', a, b⟩
    · dsimp only [wedderburnFamily, e]; rw [ctxOneD_mul_ctxOneD C hζ hl l₀.2]
      split_ifs
      · rw [ctxOneD_mul_ctxOneD C hζ hl hl]; exact ⟨1, by simp⟩
      · exact ⟨0, by rw [zero_mul, zero_smul]⟩
    · refine ⟨0, ?_⟩; dsimp only [wedderburnFamily, e]
      rw [ctxOneD_mul_ctxMatUnit C (by omega) (by omega) (hρ _ (by omega) (by omega)),
        zero_mul, zero_smul]
  rw [wedderburnFamily_span_top C hζ hρ hβ] at hle; exact fun x ↦ hle trivial

private theorem ctxMatUnit_finrank_leftIdeal {K G : Type*} [Field K] [CharZero K] [Group G]
    [Finite G] {p r m s : ℕ} {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t)
    {ζ : K} {ρ β : ℕ → K} (hζ : IsPrimitiveRoot ζ (unitOrder p r))
    (hρ : ∀ s', 1 ≤ s' → s' ≤ m → IsPrimitiveRoot (ρ s') (p ^ s'))
    (hβ : ∀ s', 1 ≤ s' → s' ≤ m → IsPrimitiveRoot (β s') (p ^ (r - s')))
    (hs : 1 ≤ s) (hsm : s ≤ m) {l : ℕ} (hl : l < p ^ (r - s)) (j : Fin (stratumDim p s)) :
    Module.finrank K
      ((Ideal.span ({ctxMatUnit C s (ρ s) (β s) l j j} : Set (MonoidAlgebra K G))).restrictScalars
        K) = p ^ (s - 1) * (p - 1) := by
  obtain ⟨s₀, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have hρs := hρ (s₀ + 1) hs hsm; have hβs := hβ (s₀ + 1) hs hsm
  let e := ctxMatUnit C (s₀ + 1) (ρ (s₀ + 1)) (β (s₀ + 1)) l j j
  let col : Fin (stratumDim p (s₀ + 1)) → MonoidAlgebra K G :=
    fun i ↦ ctxMatUnit C (s₀ + 1) (ρ (s₀ + 1)) (β (s₀ + 1)) l i j
  have hidem : IsIdempotentElem e := by
    change e * e = e; simpa [e] using ctxMatUnit_mul_sameStratum C hs hsm hρs hβs hl hl j j j j
  have hspan_eq : (Ideal.span ({e} : Set (MonoidAlgebra K G))).restrictScalars K =
      Submodule.span K (Set.range col) := by
    apply le_antisymm
    · let S : Submodule K (MonoidAlgebra K G) :=
        { carrier := {x | x * e ∈ Submodule.span K (Set.range col)}
          zero_mem' := by dsimp; rw [zero_mul]; exact Submodule.zero_mem _
          add_mem' := fun ha hb ↦ by dsimp at ha hb ⊢; rw [add_mul]; exact Submodule.add_mem _ ha hb
          smul_mem' := fun r₀ _ ha ↦ by
            dsimp at ha ⊢; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha }
      have hle : Submodule.span K (Set.range (wedderburnFamily C ζ ρ β)) ≤ S := by
        rw [Submodule.span_le]; rintro _ ⟨y, rfl⟩
        change wedderburnFamily C ζ ρ β y * e ∈ Submodule.span K (Set.range col)
        rcases y with l₀ | ⟨s', l', a, b⟩
        · simp only [wedderburnFamily]; rw [ctxOneD_mul_ctxMatUnit C hs hsm hρs]
          exact Submodule.zero_mem _
        · by_cases hss' : s'.1 = s₀
          · have hs_eq : s'.1 + 1 = s₀ + 1 := congrArg (· + 1) hss'
            dsimp only [wedderburnFamily, e]; revert l' a b; rw [hs_eq]; intro l' a b
            rw [ctxMatUnit_mul_sameStratum C hs hsm hρs hβs l'.2 hl]
            split_ifs with hcond
            · rcases hcond with ⟨hl_eq, rfl⟩; rw [hl_eq]; exact Submodule.subset_span ⟨a, rfl⟩
            · exact Submodule.zero_mem _
          · dsimp only [wedderburnFamily, e]
            rw [ctxMatUnit_mul_of_ne_stratum C (by omega) hsm (by omega)
              (hρ _ (by omega) (by omega)) hρs]; exact Submodule.zero_mem _
      rw [wedderburnFamily_span_top C hζ hρ hβ] at hle
      intro x hx
      rw [Submodule.restrictScalars_mem, TauCeti.mem_span_singleton_iff_mul_eq_self hidem] at hx
      rw [← hx]; exact hle trivial
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.restrictScalars_mem,
        TauCeti.mem_span_singleton_iff_mul_eq_self hidem]
      simpa [col, e] using ctxMatUnit_mul_sameStratum C hs hsm hρs hβs hl hl i j j j
  have hli : LinearIndependent K col := by
    let emb : Fin (stratumDim p (s₀ + 1)) → WedderburnIdx p r m :=
      fun i ↦ Sum.inr ⟨⟨s₀, by omega⟩, ⟨l, hl⟩, i, j⟩
    exact (wedderburnFamily_linearIndependent C hζ hρ hβ).comp emb fun i₁ i₂ h ↦ by
      dsimp [emb] at h; injection h with h'
      have h2 := (Sigma.mk.inj_iff.mp h').2; rw [heq_eq_eq] at h2
      exact congrArg (fun p ↦ p.2.1) h2
  change Module.finrank K ((Ideal.span ({e} : Set (MonoidAlgebra K G))).restrictScalars K) = _
  rw [hspan_eq, finrank_span_eq_card hli, Fintype.card_fin, stratumDim_of_pos p hs]

private theorem exists_stratum_roots_of_primitive {K : Type*} [Field K] {p r m : ℕ}
    (hp : p.Prime) (hm : m ≤ r) {ω : K} (hω : IsPrimitiveRoot ω (p ^ r)) :
    ∃ (ρ β : ℕ → K), (∀ s, 1 ≤ s → s ≤ m → IsPrimitiveRoot (ρ s) (p ^ s)) ∧
      (∀ s, 1 ≤ s → s ≤ m → IsPrimitiveRoot (β s) (p ^ (r - s))) :=
  ⟨fun s ↦ ω ^ (p ^ (r - s)), fun s ↦ ω ^ (p ^ s),
    fun s _ hsm ↦
      hω.pow (pow_pos hp.pos r) (by rw [← pow_add, Nat.sub_add_cancel (le_trans hsm hm)]),
    fun s _ hsm ↦
      hω.pow (pow_pos hp.pos r) (by rw [← pow_add, Nat.add_sub_cancel' (le_trans hsm hm)])⟩

private theorem exists_zpow_val_modEq_of_coprime {p r s : ℕ} (hp : p.Prime)
    (hs : 1 ≤ s) (hsr : s ≤ r) {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r)
    {i : ℕ} (hi : Nat.Coprime i (p ^ s)) :
    ∃ k : Fin (stratumDim p s),
      Nat.ModEq (p ^ s) ((t ^ (-(k.1 : ℤ)) : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val i := by
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  let u : (ZMod (p ^ s))ˣ := ZMod.unitOfCoprime i hi
  let ts := ZMod.unitsMap (pow_dvd_pow p hsr) t
  have hord : orderOf ts = unitOrder p s := orderOf_unitsMap_prime_pow hp hs hsr ht
  have hmem : u⁻¹ ∈ Subgroup.zpowers ts := by
    have htop : Subgroup.zpowers ts = ⊤ := Subgroup.eq_top_of_card_eq _
      (by rw [Nat.card_zpowers, hord, card_units_zmod_prime_pow hp hs])
    rw [htop]; trivial
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hdim : stratumDim p s = unitOrder p s := by rw [stratumDim_of_pos p hs, unitOrder_def]
  have hord_pos : 0 < unitOrder p s := by
    rw [unitOrder_def]; exact Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)
  have hmod_le := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hord_pos)
  have hmod_nn := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hord_pos.ne')
  let k0 : ℕ := (z % (unitOrder p s : ℤ)).toNat
  refine ⟨⟨k0, by rw [hdim]; omega⟩, ?_⟩
  have hmod : (k0 : ℤ) ≡ z [ZMOD (unitOrder p s : ℤ)] := by
    dsimp [k0]; rw [Int.toNat_of_nonneg hmod_nn]; exact Int.mod_modEq z (unitOrder p s)
  have hts_eq : ts ^ (-(k0 : ℤ)) = u := by
    rw [← hord] at hmod; obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod.symm
    have hpow : ts ^ (k0 : ℤ) = ts ^ z := by
      rw [show (k0 : ℤ) = z + (orderOf ts : ℤ) * q by linarith, zpow_add, zpow_mul, zpow_natCast,
        pow_orderOf_eq_one, one_zpow, mul_one]
    rw [zpow_neg, hpow, hz, inv_inv]
  have hcast : ((((t ^ (-(k0 : ℤ)) : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val : ℕ) : ZMod (p ^ s)) =
      (i : ZMod (p ^ s)) := by
    rw [← unitsMap_val_eq_natCast_val hp hsr (t ^ (-(k0 : ℤ))), map_zpow]
    change ((ts ^ (-(k0 : ℤ)) : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) = (i : ZMod (p ^ s))
    rw [hts_eq]; exact ZMod.coe_unitOfCoprime i hi
  exact (ZMod.natCast_eq_natCast_iff _ i (p ^ s)).mp hcast

private theorem ctx_diag_eq {K G : Type*} [Field K] [Group G] {p r m s : ℕ}
    {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t) (hs : 1 ≤ s) (hsm : s ≤ m)
    {ρ β : K} (hρ : IsPrimitiveRoot ρ (p ^ s)) (l : ℕ) {i : ℕ} (hi : Nat.Coprime i (p ^ s)) :
    ∃ k : Fin (stratumDim p s),
      cyclicCharAvg (p ^ (r - s)) (C.τ₀ ^ (p ^ (s - 1) * (p - 1))) (β ^ l) *
        cyclicCharAvg (p ^ m) C.g₀ (ρ ^ i) = ctxMatUnit C s ρ β l k k := by
  obtain ⟨k, hk⟩ := exists_zpow_val_modEq_of_coprime C.hp hs (le_trans hsm C.hm) C.ht hi
  refine ⟨k, ?_⟩; rw [ctxMatUnit]
  have hcomm := commute_single_zpow_cyclicCharAvg_pow C.τ₀ (p ^ (r - s))
    (p ^ (s - 1) * (p - 1)) (β ^ l) (-(k.1 : ℤ))
  have hconj := C.conj_avg (pow_root_prime_pow_of_le hsm hρ.pow_eq_one) 1 (k.1 : ℤ)
  rw [pow_one, one_mul, pow_eq_pow_of_mod_eq hρ.pow_eq_one hk] at hconj
  calc
    cyclicCharAvg (p ^ (r - s)) (C.τ₀ ^ (p ^ (s - 1) * (p - 1))) (β ^ l) *
        cyclicCharAvg (p ^ m) C.g₀ (ρ ^ i)
      = cyclicCharAvg (p ^ (r - s)) (C.τ₀ ^ (p ^ (s - 1) * (p - 1))) (β ^ l) *
          (MonoidAlgebra.single (C.τ₀ ^ (-(k.1 : ℤ))) (1 : K) *
            cyclicCharAvg (p ^ m) C.g₀ ρ * MonoidAlgebra.single (C.τ₀ ^ (k.1 : ℤ)) (1 : K)) := by
        rw [hconj]
    _ = (cyclicCharAvg (p ^ (r - s)) (C.τ₀ ^ (p ^ (s - 1) * (p - 1))) (β ^ l) *
          MonoidAlgebra.single (C.τ₀ ^ (-(k.1 : ℤ))) (1 : K)) *
          cyclicCharAvg (p ^ m) C.g₀ ρ * MonoidAlgebra.single (C.τ₀ ^ (k.1 : ℤ)) (1 : K) := by
        simp only [mul_assoc]
    _ = _ := by rw [← hcomm.eq]; simp only [mul_assoc]

private theorem ctx_prim_and_finrank {K G : Type*} [Field K] [CharZero K] [Group G] [Finite G]
    {p r m s : ℕ} {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t) (hs : 1 ≤ s) (hsm : s ≤ m)
    {ω ζ ρ β : K} (hω : IsPrimitiveRoot ω (p ^ r)) (hζ : IsPrimitiveRoot ζ (unitOrder p r))
    (hρ : IsPrimitiveRoot ρ (p ^ s)) (hβ : IsPrimitiveRoot β (p ^ (r - s)))
    {l i : ℕ} (hl : l < p ^ (r - s)) (hi : Nat.Coprime i (p ^ s)) :
    let e := cyclicCharAvg (p ^ (r - s)) (C.τ₀ ^ (p ^ (s - 1) * (p - 1))) (β ^ l) *
      cyclicCharAvg (p ^ m) C.g₀ (ρ ^ i)
    TauCeti.IsPrimitiveIdempotent e ∧
      Module.finrank K ((Ideal.span ({e} : Set (MonoidAlgebra K G))).restrictScalars K) =
        p ^ (s - 1) * (p - 1) := by
  classical
  intro e
  obtain ⟨ρf, βf, hρf, hβf⟩ := exists_stratum_roots_of_primitive C.hp C.hm hω
  let ρ' : ℕ → K := fun s' ↦ if s' = s then ρ else ρf s'
  let β' : ℕ → K := fun s' ↦ if s' = s then β else βf s'
  have hρ' : ∀ s', 1 ≤ s' → s' ≤ m → IsPrimitiveRoot (ρ' s') (p ^ s') := fun s' h1 h2 ↦ by
    dsimp [ρ']; split_ifs with h <;> [exact h ▸ hρ; exact hρf s' h1 h2]
  have hβ' : ∀ s', 1 ≤ s' → s' ≤ m → IsPrimitiveRoot (β' s') (p ^ (r - s')) := fun s' h1 h2 ↦ by
    dsimp [β']; split_ifs with h <;> [exact h ▸ hβ; exact hβf s' h1 h2]
  obtain ⟨k, hk⟩ := ctx_diag_eq C hs hsm (β := β) hρ l hi
  have he : e = ctxMatUnit C s (ρ' s) (β' s) l k k := by
    dsimp [e]; rw [hk, show ρ' s = ρ by simp [ρ'], show β' s = β by simp [β']]
  rw [he]
  exact ⟨ctxMatUnit_diag_isPrimitiveIdempotent C hζ hρ' hβ' hs hsm hl k,
    ctxMatUnit_finrank_leftIdeal C hζ hρ' hβ' hs hsm hl k⟩

private theorem ctx_primitiveIdempotents_family {K G : Type*} [Field K] [CharZero K] [Group G]
    [Finite G] {p r m s : ℕ} {t : (ZMod (p ^ r))ˣ} (C : SemidirectCtx G p r m t)
    (hs : 1 ≤ s) (hsm : s ≤ m) {ω ζ ρ β : K}
    (hω : IsPrimitiveRoot ω (p ^ r)) (hζ : IsPrimitiveRoot ζ (unitOrder p r))
    (hρ : IsPrimitiveRoot ρ (p ^ s)) (hβ : IsPrimitiveRoot β (p ^ (r - s))) :
    let I := Fin (p ^ (r - s)) × {i : ℕ // 1 ≤ i ∧ i ≤ p ^ s ∧ Nat.Coprime i (p ^ s)}
    let e : I → MonoidAlgebra K G := fun ⟨l, i⟩ ↦
      cyclicCharAvg (p ^ (r - s)) (C.τ₀ ^ (p ^ (s - 1) * (p - 1))) (β ^ l.1) *
        cyclicCharAvg (p ^ m) C.g₀ (ρ ^ i.1)
    OrthogonalIdempotents e ∧
      (∀ x : I, TauCeti.IsPrimitiveIdempotent (e x)) ∧
      (∀ (l : Fin (p ^ (r - s)))
        (i₁ i₂ : {i : ℕ // 1 ≤ i ∧ i ≤ p ^ s ∧ Nat.Coprime i (p ^ s)}),
        ∃ z : ℤ, MonoidAlgebra.single (C.τ₀ ^ (-z)) (1 : K) * e (l, i₁) *
          MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) = e (l, i₂)) ∧
      (∀ x : I, Module.finrank K
        ((Ideal.span ({e x} : Set (MonoidAlgebra K G))).restrictScalars K) =
          p ^ (s - 1) * (p - 1)) := by
  classical
  intro I e
  have hprim : ∀ x : I, TauCeti.IsPrimitiveIdempotent (e x) ∧
      Module.finrank K ((Ideal.span ({e x} : Set (MonoidAlgebra K G))).restrictScalars K) =
        p ^ (s - 1) * (p - 1) := fun ⟨l, i⟩ ↦
    ctx_prim_and_finrank C hs hsm hω hζ hρ hβ l.2 i.2.2.2
  have hortho : OrthogonalIdempotents e := by
    refine ⟨fun x ↦ (hprim x).1.isIdempotentElem, fun ⟨l₁, i₁⟩ ⟨l₂, i₂⟩ hne ↦ ?_⟩
    obtain ⟨k₁, hk₁⟩ := ctx_diag_eq C hs hsm (β := β) hρ l₁.1 i₁.2.2.2
    obtain ⟨k₂, hk₂⟩ := ctx_diag_eq C hs hsm (β := β) hρ l₂.1 i₂.2.2.2
    dsimp only [e]; rw [hk₁, hk₂, ctxMatUnit_mul_sameStratum C hs hsm hρ hβ l₁.2 l₂.2]
    refine ite_eq_right_iff.mpr fun ⟨hl_eq, hk_eq⟩ ↦ False.elim (hne ?_)
    have hl_fin : l₁ = l₂ := Fin.ext hl_eq; subst hl_fin hk_eq
    have hρ_m := pow_root_prime_pow_of_le hsm hρ.pow_eq_one
    have hc₁ : (ρ ^ i₁.1) ^ (p ^ m) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hρ_m, one_pow]
    have hc₂ : (ρ ^ i₂.1) ^ (p ^ m) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hρ_m, one_pow]
    have hmul : e (l₁, i₁) * cyclicCharAvg (p ^ m) C.g₀ (ρ ^ i₂.1) = e (l₁, i₂) := by
      dsimp only [e]
      rw [hk₁.trans hk₂.symm, mul_assoc,
        cyclicCharAvg_mul_eq_self (Nat.one_le_pow _ p C.hp.pos) C.hg_pow hc₂]
    have hρeq : ρ ^ i₁.1 = ρ ^ i₂.1 := by
      by_contra hne_ρ; dsimp only [e] at hmul
      rw [mul_assoc, cyclicCharAvg_mul_eq_zero_of_ne (Nat.one_le_pow _ p C.hp.pos) C.hg_pow hc₁ hc₂
        hne_ρ, mul_zero] at hmul
      exact (hprim ⟨l₁, i₂⟩).1.ne_zero hmul.symm
    have hlt_aux : ∀ u : {i : ℕ // 1 ≤ i ∧ i ≤ p ^ s ∧ Nat.Coprime i (p ^ s)}, u.1 < p ^ s :=
      fun u ↦ by
        rcases lt_or_eq_of_le u.2.2.1 with hlt | heq_p
        · exact hlt
        · have hcop := u.2.2.2; rw [heq_p, Nat.coprime_self] at hcop
          have : 1 < p ^ s := one_lt_pow₀ C.hp.one_lt (by omega); omega
    exact Prod.ext rfl (Subtype.ext (hρ.pow_inj (hlt_aux i₁) (hlt_aux i₂) hρeq))
  have hconj : ∀ (l : Fin (p ^ (r - s)))
      (i₁ i₂ : {i : ℕ // 1 ≤ i ∧ i ≤ p ^ s ∧ Nat.Coprime i (p ^ s)}),
      ∃ z : ℤ, MonoidAlgebra.single (C.τ₀ ^ (-z)) (1 : K) * e (l, i₁) *
        MonoidAlgebra.single (C.τ₀ ^ z) (1 : K) = e (l, i₂) := fun l i₁ i₂ ↦ by
    obtain ⟨k₁, hk₁⟩ := ctx_diag_eq C hs hsm (β := β) hρ l.1 i₁.2.2.2
    obtain ⟨k₂, hk₂⟩ := ctx_diag_eq C hs hsm (β := β) hρ l.1 i₂.2.2.2
    refine ⟨(k₂.1 : ℤ) - (k₁.1 : ℤ), ?_⟩; dsimp only [e]; rw [hk₁, hk₂, ctxMatUnit, ctxMatUnit]
    calc _ = (MonoidAlgebra.single (C.τ₀ ^ (-((k₂.1 : ℤ) - (k₁.1 : ℤ)))) (1 : K) *
            MonoidAlgebra.single (C.τ₀ ^ (-(k₁.1 : ℤ))) (1 : K)) *
          (cyclicCharAvg (p ^ (r - s)) (C.τ₀ ^ (p ^ (s - 1) * (p - 1))) (β ^ l.1) *
            cyclicCharAvg (p ^ m) C.g₀ ρ) *
          (MonoidAlgebra.single (C.τ₀ ^ (k₁.1 : ℤ)) (1 : K) *
            MonoidAlgebra.single (C.τ₀ ^ ((k₂.1 : ℤ) - (k₁.1 : ℤ))) (1 : K)) := by
          simp only [mul_assoc]
      _ = _ := by
          rw [single_zpow_mul_single_zpow, single_zpow_mul_single_zpow]
          rw [show -((k₂.1 : ℤ) - (k₁.1 : ℤ)) + -(k₁.1 : ℤ) = -(k₂.1 : ℤ) by ring,
            show (k₁.1 : ℤ) + ((k₂.1 : ℤ) - (k₁.1 : ℤ)) = (k₂.1 : ℤ) by ring]
  exact ⟨hortho, fun x ↦ (hprim x).1, hconj, fun x ↦ (hprim x).2⟩

/-! #### Instantiating the Semidirect Engine for $G_r$ and $SG_r$ -/

private def ctxGr {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) :
    SemidirectCtx (GroupGr p r) p r r t where
  hp := hp; hodd := hodd; hr := hr; hm := le_rfl; ht := ht; g₀ := genG p r; τ₀ := genTau t
  hg_ord := genG_pow_eq_one_iff p r; hτ_ord := genTau_pow_eq_one_iff ht
  hdisj := genTau_pow_mul_genG_pow_eq_one t; hconj := genTau_zpow_conj_genG_pow_val hp t
  hcard := card_groupGr hp hr

private def ctxSGr {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) :
    SemidirectCtx (GroupSGr p r) p r (r - 1) t where
  hp := hp; hodd := hodd; hr := hr; hm := Nat.sub_le r 1; ht := ht
  g₀ := genGp p r; τ₀ := genTauSG t; hg_ord := genGp_pow_eq_one_iff hp hr
  hτ_ord := fun j ↦ by
    rw [← Subtype.coe_inj, Subgroup.coe_pow, coe_genTauSG, Subgroup.coe_one]
    exact genTau_pow_eq_one_iff ht j
  hdisj := fun a b h ↦ by
    have ⟨ha, hb⟩ := genTau_pow_mul_genG_pow_eq_one t a (p * b)
      (by simpa [pow_mul] using congrArg Subtype.val h)
    exact ⟨Subtype.ext (by simpa using ha), Subtype.ext (by simpa [pow_mul] using hb)⟩
  hconj := fun z j ↦ Subtype.ext <| by
    calc (genTauSG t ^ (-z) * genGp p r ^ j * genTauSG t ^ z : GroupGr p r)
        = genTau t ^ (-z) * genG p r ^ (p * j) * genTau t ^ z := by simp [pow_mul]
      _ = genG p r ^ (((t ^ z : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val * (p * j)) :=
          genTau_zpow_conj_genG_pow_val hp t z (p * j)
      _ = genG p r ^ (p * (((t ^ z : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val * j)) := by ring_nf
      _ = _ := by simp [pow_mul]
  hcard := card_groupSGr hp hr

/-! ### Part 2: Conjugation, Commutation, and Matrix Units — Theorems 2.5 and 2.6 -/

/-- Conjugation law $\tau^{-m} E^{(r, s)}_{\rho^i} \tau^m = E^{(r, s)}_{\rho^{i \cdot t^{-m}}}$ in
$KG_r$. -/
theorem genTau_zpow_conj_idempotentE {K : Type*} [Field K] {p r : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hr : 1 ≤ r) {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r)
    {ρ : K} (hρ : ρ ^ (p ^ r) = 1) (i : ℕ) (m : ℤ) :
    MonoidAlgebra.single (genTau t ^ (-m)) (1 : K) * idempotentE p r ρ i *
        MonoidAlgebra.single (genTau t ^ m) (1 : K) =
      idempotentE p r ρ (i * ((t ^ (-m) : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val) := by
  rw [idempotentE_eq_avg, idempotentE_eq_avg]; exact (ctxGr hp hodd hr ht).conj_avg hρ i m

/-- Conjugation law
$\tau^{-m} \mathbb{E}^{(r, s)}_{\rho^i} \tau^m = \mathbb{E}^{(r, s)}_{\rho^{i \cdot t^{-m}}}$ in
$KSG_r$. -/
theorem genTauSG_zpow_conj_idempotentESG {K : Type*} [Field K] {p r : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hr : 1 ≤ r) {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r)
    {ρ : K} (hρ : ρ ^ (p ^ (r - 1)) = 1) (i : ℕ) (m : ℤ) :
    MonoidAlgebra.single (genTauSG t ^ (-m)) (1 : K) * idempotentESG p r ρ i *
        MonoidAlgebra.single (genTauSG t ^ m) (1 : K) =
      idempotentESG p r ρ (i * ((t ^ (-m) : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val) := by
  rw [idempotentESG_eq_avg, idempotentESG_eq_avg]; exact (ctxSGr hp hodd hr ht).conj_avg hρ i m

/-- Commutation of $T^{(r, s)}_l$ with $E^{(r, s)}_{\rho^i}$ for $1 \le s \le r$. -/
theorem commute_idempotentT_idempotentE {K : Type*} [Field K] {p r s : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hs : 1 ≤ s) (hsr : s ≤ r) {t : (ZMod (p ^ r))ˣ}
    (ht : orderOf t = unitOrder p r) {ρ : K} (hρ : ρ ^ (p ^ s) = 1) (β : K) (l i : ℕ) :
    Commute (idempotentT p r s t β l) (idempotentE p r ρ i) := by
  rw [idempotentT_eq_avg, idempotentE_eq_avg]
  exact (ctxGr hp hodd (le_trans hs hsr) ht).commute_stratum_avg hs hsr hρ β l i

/-- Commutation of $T^{(r, s)}_l$ with $\mathbb{E}^{(r, s)}_{\rho^i}$ in $KSG_r$ for
$1 \le s \le r - 1$. -/
theorem commute_idempotentTSG_idempotentESG {K : Type*} [Field K] {p r s : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hs : 1 ≤ s) (hsr : s ≤ r - 1) {t : (ZMod (p ^ r))ˣ}
    (ht : orderOf t = unitOrder p r) {ρ : K} (hρ : ρ ^ (p ^ s) = 1) (β : K) (l i : ℕ) :
    Commute (idempotentTSG p r s t β l) (idempotentESG p r ρ i) := by
  rw [idempotentTSG_eq_avg, idempotentESG_eq_avg]
  exact (ctxSGr hp hodd (by omega) ht).commute_stratum_avg hs hsr hρ β l i

/-- Matrix unit $E^{(s_r, l)}_{i j} = \tau^{-(i - 1)} E^{(s_r, l)}_1 \tau^{i - 1} \tau^{j - i}$
in $KG_r$ where $E^{(s_r, l)}_1 = T^{(r, s)}_l E^{(r, s)}_\rho$ (Theorem 2.5).
Zero-indexed on `Fin (stratumDim p s)` so index `i` represents $i + 1$. -/
noncomputable def matrixUnitGr {K : Type*} [Field K] (p r s : ℕ) (t : (ZMod (p ^ r))ˣ)
    (ρ β : K) (l : ℕ) (i j : Fin (stratumDim p s)) : MonoidAlgebra K (GroupGr p r) :=
  MonoidAlgebra.single (genTau t ^ (-(i.1 : ℤ))) (1 : K) *
    (idempotentT p r s t β l * idempotentE p r ρ 1) *
    MonoidAlgebra.single (genTau t ^ (i.1 : ℤ)) (1 : K) *
    MonoidAlgebra.single (genTau t ^ ((j.1 : ℤ) - (i.1 : ℤ))) (1 : K)

theorem matrixUnitGr_def {K : Type*} [Field K] (p r s : ℕ) (t : (ZMod (p ^ r))ˣ)
    (ρ β : K) (l : ℕ) (i j : Fin (stratumDim p s)) :
    matrixUnitGr p r s t ρ β l i j =
      MonoidAlgebra.single (genTau t ^ (-(i.1 : ℤ))) (1 : K) *
        (idempotentT p r s t β l * idempotentE p r ρ 1) *
        MonoidAlgebra.single (genTau t ^ (i.1 : ℤ)) (1 : K) *
        MonoidAlgebra.single (genTau t ^ ((j.1 : ℤ) - (i.1 : ℤ))) (1 : K) := by rfl

/-- Simplified two-sided shift form $\tau^{-i} (T^{(r, s)}_l E^{(r, s)}_\rho) \tau^j$ of
`matrixUnitGr`. -/
theorem matrixUnitGr_eq {K : Type*} [Field K] (p r s : ℕ) (t : (ZMod (p ^ r))ˣ)
    (ρ β : K) (l : ℕ) (i j : Fin (stratumDim p s)) :
    matrixUnitGr p r s t ρ β l i j =
      MonoidAlgebra.single (genTau t ^ (-(i.1 : ℤ))) (1 : K) *
        (idempotentT p r s t β l * idempotentE p r ρ 1) *
        MonoidAlgebra.single (genTau t ^ (j.1 : ℤ)) (1 : K) := by
  rw [matrixUnitGr_def, mul_assoc _ (MonoidAlgebra.single (genTau t ^ (i.1 : ℤ)) (1 : K)),
    single_zpow_mul_single_zpow, add_sub_cancel]

/-- Matrix unit
$\mathbb{E}^{(s_r, l)}_{i j} = \tau^{-(i - 1)} \mathbb{E}^{(s_r, l)}_1 \tau^{i - 1} \tau^{j - i}$
in $KSG_r$ where $\mathbb{E}^{(s_r, l)}_1 = T^{(r, s)}_l \mathbb{E}^{(r, s)}_\rho$
(Theorem 2.6). -/
noncomputable def matrixUnitSGr {K : Type*} [Field K] (p r s : ℕ) (t : (ZMod (p ^ r))ˣ)
    (ρ β : K) (l : ℕ) (i j : Fin (stratumDim p s)) : MonoidAlgebra K (GroupSGr p r) :=
  MonoidAlgebra.single (genTauSG t ^ (-(i.1 : ℤ))) (1 : K) *
    (idempotentTSG p r s t β l * idempotentESG p r ρ 1) *
    MonoidAlgebra.single (genTauSG t ^ (i.1 : ℤ)) (1 : K) *
    MonoidAlgebra.single (genTauSG t ^ ((j.1 : ℤ) - (i.1 : ℤ))) (1 : K)

theorem matrixUnitSGr_def {K : Type*} [Field K] (p r s : ℕ) (t : (ZMod (p ^ r))ˣ)
    (ρ β : K) (l : ℕ) (i j : Fin (stratumDim p s)) :
    matrixUnitSGr p r s t ρ β l i j =
      MonoidAlgebra.single (genTauSG t ^ (-(i.1 : ℤ))) (1 : K) *
        (idempotentTSG p r s t β l * idempotentESG p r ρ 1) *
        MonoidAlgebra.single (genTauSG t ^ (i.1 : ℤ)) (1 : K) *
        MonoidAlgebra.single (genTauSG t ^ ((j.1 : ℤ) - (i.1 : ℤ))) (1 : K) := by rfl

/-- Simplified two-sided shift form $\tau^{-i} (T^{(r, s)}_l \mathbb{E}^{(r, s)}_\rho) \tau^j$ of
`matrixUnitSGr`. -/
theorem matrixUnitSGr_eq {K : Type*} [Field K] (p r s : ℕ) (t : (ZMod (p ^ r))ˣ)
    (ρ β : K) (l : ℕ) (i j : Fin (stratumDim p s)) :
    matrixUnitSGr p r s t ρ β l i j =
      MonoidAlgebra.single (genTauSG t ^ (-(i.1 : ℤ))) (1 : K) *
        (idempotentTSG p r s t β l * idempotentESG p r ρ 1) *
        MonoidAlgebra.single (genTauSG t ^ (j.1 : ℤ)) (1 : K) := by
  rw [matrixUnitSGr_def, mul_assoc _ (MonoidAlgebra.single (genTauSG t ^ (i.1 : ℤ)) (1 : K)),
    single_zpow_mul_single_zpow, add_sub_cancel]

private theorem matrixUnitGr_eq_ctx {K : Type*} [Field K] {p r s : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r) {t : (ZMod (p ^ r))ˣ}
    (ht : orderOf t = unitOrder p r) (ρ β : K) (l : ℕ) (i j : Fin (stratumDim p s)) :
    matrixUnitGr p r s t ρ β l i j = ctxMatUnit (ctxGr hp hodd hr ht) s ρ β l i j := by
  rw [matrixUnitGr_eq, idempotentT_eq_avg, idempotentE_eq_avg, pow_one, ctxMatUnit]; rfl

private theorem matrixUnitSGr_eq_ctx {K : Type*} [Field K] {p r s : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r) {t : (ZMod (p ^ r))ˣ}
    (ht : orderOf t = unitOrder p r) (ρ β : K) (l : ℕ) (i j : Fin (stratumDim p s)) :
    matrixUnitSGr p r s t ρ β l i j = ctxMatUnit (ctxSGr hp hodd hr ht) s ρ β l i j := by
  rw [matrixUnitSGr_eq, idempotentTSG_eq_avg, idempotentESG_eq_avg, pow_one, ctxMatUnit]; rfl

/-- Non-vanishing of every matrix unit $E^{(s_r, l)}_{i j} \ne 0$ in $KG_r$. -/
theorem matrixUnitGr_ne_zero {K : Type*} [Field K] [CharZero K] {p r s : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hs : 1 ≤ s) (hsr : s ≤ r) {t : (ZMod (p ^ r))ˣ}
    (ht : orderOf t = unitOrder p r) {ρ β : K}
    (hρ : ρ ^ (p ^ s) = 1) (hβ : β ^ (p ^ (r - s)) = 1) (l : ℕ) (i j : Fin (stratumDim p s)) :
    matrixUnitGr p r s t ρ β l i j ≠ 0 := by
  rw [matrixUnitGr_eq_ctx hp hodd (le_trans hs hsr) ht]
  exact ctxMatUnit_ne_zero _ hs hsr hρ hβ l i j

/-- Non-vanishing of every matrix unit $\mathbb{E}^{(s_r, l)}_{i j} \ne 0$ in $KSG_r$. -/
theorem matrixUnitSGr_ne_zero {K : Type*} [Field K] [CharZero K] {p r s : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hs : 1 ≤ s) (hsr : s ≤ r - 1) {t : (ZMod (p ^ r))ˣ}
    (ht : orderOf t = unitOrder p r) {ρ β : K}
    (hρ : ρ ^ (p ^ s) = 1) (hβ : β ^ (p ^ (r - s)) = 1) (l : ℕ) (i j : Fin (stratumDim p s)) :
    matrixUnitSGr p r s t ρ β l i j ≠ 0 := by
  rw [matrixUnitSGr_eq_ctx hp hodd (by omega) ht]
  exact ctxMatUnit_ne_zero _ hs hsr hρ hβ l i j

/-- Theorem 2.5 (`\label{thm 5.1}`, intra-stratum multiplication in $KG_r$):
$E^{(s_r, l_1)}_{i j} E^{(s_r, l_2)}_{k m} =
\delta_{l_1, l_2} \delta_{j, k} E^{(s_r, l_1)}_{i m}$. -/
theorem matrixUnitGr_mul_sameStratum {K : Type*} [Field K] [CharZero K] {p r s : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hs : 1 ≤ s) (hsr : s ≤ r) {t : (ZMod (p ^ r))ˣ}
    (ht : orderOf t = unitOrder p r) {ρ β : K}
    (hρ : IsPrimitiveRoot ρ (p ^ s)) (hβ : IsPrimitiveRoot β (p ^ (r - s)))
    {l₁ l₂ : ℕ} (hl₁ : l₁ < p ^ (r - s)) (hl₂ : l₂ < p ^ (r - s))
    (i j k m : Fin (stratumDim p s)) :
    matrixUnitGr p r s t ρ β l₁ i j * matrixUnitGr p r s t ρ β l₂ k m =
      if l₁ = l₂ ∧ j = k then matrixUnitGr p r s t ρ β l₁ i m else 0 := by
  simp_rw [matrixUnitGr_eq_ctx hp hodd (le_trans hs hsr) ht]
  exact ctxMatUnit_mul_sameStratum _ hs hsr hρ hβ hl₁ hl₂ i j k m

/-- Theorem 2.5 (`\label{thm 5.1}`, same-block matrix-unit law in $KG_r$). -/
theorem matrixUnitGr_mul_same {K : Type*} [Field K] [CharZero K] {p r s : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hs : 1 ≤ s) (hsr : s ≤ r) {t : (ZMod (p ^ r))ˣ}
    (ht : orderOf t = unitOrder p r) {ρ β : K}
    (hρ : IsPrimitiveRoot ρ (p ^ s)) (hβ : IsPrimitiveRoot β (p ^ (r - s)))
    {l : ℕ} (hl : l < p ^ (r - s)) (i j k m : Fin (stratumDim p s)) :
    matrixUnitGr p r s t ρ β l i j * matrixUnitGr p r s t ρ β l k m =
      if j = k then matrixUnitGr p r s t ρ β l i m else 0 := by
  simpa using matrixUnitGr_mul_sameStratum hp hodd hs hsr ht hρ hβ hl hl i j k m

/-- Inter-stratum orthogonality of matrix units in $KG_r$ ($s_1 \ne s_2$). -/
theorem matrixUnitGr_mul_of_ne_stratum {K : Type*} [Field K] {p r s₁ s₂ : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r) (hs₁ : s₁ ≤ r) (hs₂ : s₂ ≤ r) (hne : s₁ ≠ s₂)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) {ρ₁ β₁ ρ₂ β₂ : K}
    (hρ₁ : IsPrimitiveRoot ρ₁ (p ^ s₁)) (hρ₂ : IsPrimitiveRoot ρ₂ (p ^ s₂))
    (l₁ l₂ : ℕ) (i j : Fin (stratumDim p s₁)) (k m : Fin (stratumDim p s₂)) :
    matrixUnitGr p r s₁ t ρ₁ β₁ l₁ i j * matrixUnitGr p r s₂ t ρ₂ β₂ l₂ k m = 0 := by
  simp_rw [matrixUnitGr_eq_ctx hp hodd hr ht]
  exact ctxMatUnit_mul_of_ne_stratum _ hs₁ hs₂ hne hρ₁ hρ₂ l₁ l₂ i j k m

/-- Orthogonality of 1D idempotents $T^{(r)}_{l_0} E^{(r, 0)}_1$ with higher-stratum matrix units
in $KG_r$. -/
theorem idempotentT0_mul_matrixUnitGr {K : Type*} [Field K] {p r s : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hs : 1 ≤ s) (hsr : s ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) {ζ ρ β : K}
    (hρ : IsPrimitiveRoot ρ (p ^ s)) (l₀ l : ℕ) (i j : Fin (stratumDim p s)) :
    (idempotentT0 p r t ζ l₀ * idempotentE p r (1 : K) 1) * matrixUnitGr p r s t ρ β l i j = 0 := by
  have hr : 1 ≤ r := le_trans hs hsr
  rw [matrixUnitGr_eq_ctx hp hodd hr ht, idempotentT0_eq_avg, idempotentE_eq_avg, one_pow]
  exact ctxOneD_mul_ctxMatUnit (ctxGr hp hodd hr ht) hs hsr (ζ := ζ) (β := β) hρ l₀ l i j

/-- Theorem 2.6 (`\label{thm 5.3}`, intra-stratum multiplication in $KSG_r$):
$\mathbb{E}^{(s_r, l_1)}_{i j} \mathbb{E}^{(s_r, l_2)}_{k m} =
\delta_{l_1, l_2} \delta_{j, k} \mathbb{E}^{(s_r, l_1)}_{i m}$. -/
theorem matrixUnitSGr_mul_sameStratum {K : Type*} [Field K] [CharZero K] {p r s : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hs : 1 ≤ s) (hsr : s ≤ r - 1) {t : (ZMod (p ^ r))ˣ}
    (ht : orderOf t = unitOrder p r) {ρ β : K}
    (hρ : IsPrimitiveRoot ρ (p ^ s)) (hβ : IsPrimitiveRoot β (p ^ (r - s)))
    {l₁ l₂ : ℕ} (hl₁ : l₁ < p ^ (r - s)) (hl₂ : l₂ < p ^ (r - s))
    (i j k m : Fin (stratumDim p s)) :
    matrixUnitSGr p r s t ρ β l₁ i j * matrixUnitSGr p r s t ρ β l₂ k m =
      if l₁ = l₂ ∧ j = k then matrixUnitSGr p r s t ρ β l₁ i m else 0 := by
  simp_rw [matrixUnitSGr_eq_ctx hp hodd (by omega) ht]
  exact ctxMatUnit_mul_sameStratum _ hs hsr hρ hβ hl₁ hl₂ i j k m

/-- Theorem 2.6 (`\label{thm 5.3}`, same-block matrix-unit law in $KSG_r$). -/
theorem matrixUnitSGr_mul_same {K : Type*} [Field K] [CharZero K] {p r s : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hs : 1 ≤ s) (hsr : s ≤ r - 1) {t : (ZMod (p ^ r))ˣ}
    (ht : orderOf t = unitOrder p r) {ρ β : K}
    (hρ : IsPrimitiveRoot ρ (p ^ s)) (hβ : IsPrimitiveRoot β (p ^ (r - s)))
    {l : ℕ} (hl : l < p ^ (r - s)) (i j k m : Fin (stratumDim p s)) :
    matrixUnitSGr p r s t ρ β l i j * matrixUnitSGr p r s t ρ β l k m =
      if j = k then matrixUnitSGr p r s t ρ β l i m else 0 := by
  simpa using matrixUnitSGr_mul_sameStratum hp hodd hs hsr ht hρ hβ hl hl i j k m

/-- Inter-stratum orthogonality of matrix units in $KSG_r$ ($s_1 \ne s_2$). -/
theorem matrixUnitSGr_mul_of_ne_stratum {K : Type*} [Field K] {p r s₁ s₂ : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r) (hs₁ : s₁ ≤ r - 1) (hs₂ : s₂ ≤ r - 1)
    (hne : s₁ ≠ s₂) {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) {ρ₁ β₁ ρ₂ β₂ : K}
    (hρ₁ : IsPrimitiveRoot ρ₁ (p ^ s₁)) (hρ₂ : IsPrimitiveRoot ρ₂ (p ^ s₂))
    (l₁ l₂ : ℕ) (i j : Fin (stratumDim p s₁)) (k m : Fin (stratumDim p s₂)) :
    matrixUnitSGr p r s₁ t ρ₁ β₁ l₁ i j * matrixUnitSGr p r s₂ t ρ₂ β₂ l₂ k m = 0 := by
  simp_rw [matrixUnitSGr_eq_ctx hp hodd hr ht]
  exact ctxMatUnit_mul_of_ne_stratum _ hs₁ hs₂ hne hρ₁ hρ₂ l₁ l₂ i j k m

/-- Orthogonality of 1D idempotents $T^{(r)}_{l_0} \mathbb{E}^{(r, 0)}_1$ with higher-stratum
matrix units in $KSG_r$. -/
theorem idempotentT0SG_mul_matrixUnitSGr {K : Type*} [Field K] {p r s : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hs : 1 ≤ s) (hsr : s ≤ r - 1)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) {ζ ρ β : K}
    (hρ : IsPrimitiveRoot ρ (p ^ s)) (l₀ l : ℕ) (i j : Fin (stratumDim p s)) :
    (idempotentT0SG p r t ζ l₀ * idempotentESG p r (1 : K) 1) *
      matrixUnitSGr p r s t ρ β l i j = 0 := by
  rw [matrixUnitSGr_eq_ctx hp hodd (by omega) ht, idempotentT0SG_eq_avg, idempotentESG_eq_avg,
    one_pow]
  exact ctxOneD_mul_ctxMatUnit (ctxSGr hp hodd (by omega) ht) hs hsr (ζ := ζ) (β := β) hρ l₀ l i j

/-! ### Part 4: Primitive Orthogonal Conjugate Idempotents — Theorems 2.3 and 2.4 -/

/-- Each 1D idempotent $T^{(r)}_l E^{(r, 0)}_1$ ($0 \le l < p^{r - 1}(p - 1)$) is a primitive
idempotent in $KG_r$. -/
theorem isPrimitiveIdempotent_idempotentT0_mul_idempotentE {K : Type*} [Field K] [CharZero K]
    {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r) {t : (ZMod (p ^ r))ˣ}
    (ht : orderOf t = unitOrder p r) {ω ζ : K}
    (hω : IsPrimitiveRoot ω (p ^ r)) (hζ : IsPrimitiveRoot ζ (unitOrder p r))
    {l : ℕ} (hl : l < unitOrder p r) :
    TauCeti.IsPrimitiveIdempotent (idempotentT0 p r t ζ l * idempotentE p r (1 : K) 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ρf, βf, hρf, hβf⟩ := exists_stratum_roots_of_primitive hp le_rfl hω
  rw [idempotentT0_eq_avg, idempotentE_eq_avg, one_pow]
  exact ctxOneD_isPrimitiveIdempotent (ctxGr hp hodd hr ht) hζ hρf hβf hl

/-- Each 1D idempotent $T^{(r)}_l \mathbb{E}^{(r, 0)}_1$ ($0 \le l < p^{r - 1}(p - 1)$) is a
primitive idempotent in $KSG_r$. -/
theorem isPrimitiveIdempotent_idempotentT0SG_mul_idempotentESG {K : Type*} [Field K] [CharZero K]
    {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r) {t : (ZMod (p ^ r))ˣ}
    (ht : orderOf t = unitOrder p r) {ω ζ : K}
    (hω : IsPrimitiveRoot ω (p ^ r)) (hζ : IsPrimitiveRoot ζ (unitOrder p r))
    {l : ℕ} (hl : l < unitOrder p r) :
    TauCeti.IsPrimitiveIdempotent (idempotentT0SG p r t ζ l * idempotentESG p r (1 : K) 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ρf, βf, hρf, hβf⟩ := exists_stratum_roots_of_primitive hp (Nat.sub_le r 1) hω
  rw [idempotentT0SG_eq_avg, idempotentESG_eq_avg, one_pow]
  exact ctxOneD_isPrimitiveIdempotent (ctxSGr hp hodd hr ht) hζ hρf hβf hl

/-- Theorem 2.3 (`\label{thm 4.1}`, primitivity and ideal dimension in $KG_r$): for odd prime $p$,
$1 \le s \le r$, $0 \le l < p^{r - s}$, and $\gcd(i, p^s) = 1$,
$T^{(r, s)}_l E^{(r, s)}_{\rho^i}$ is a primitive idempotent in $KG_r$ whose generated left ideal
has $K$-dimension $p^{s - 1}(p - 1)$. -/
theorem isPrimitiveIdempotent_idempotentT_mul_idempotentE {K : Type*} [Field K] [CharZero K]
    {p r s : ℕ} (hp : p.Prime) (hodd : Odd p) (hs : 1 ≤ s) (hsr : s ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) {ω ζ ρ β : K}
    (hω : IsPrimitiveRoot ω (p ^ r)) (hζ : IsPrimitiveRoot ζ (unitOrder p r))
    (hρ : IsPrimitiveRoot ρ (p ^ s)) (hβ : IsPrimitiveRoot β (p ^ (r - s)))
    {l i : ℕ} (hl : l < p ^ (r - s)) (hi : Nat.Coprime i (p ^ s)) :
    TauCeti.IsPrimitiveIdempotent (idempotentT p r s t β l * idempotentE p r ρ i) ∧
      Module.finrank K
        ((Ideal.span ({idempotentT p r s t β l * idempotentE p r ρ i} :
          Set (MonoidAlgebra K (GroupGr p r)))).restrictScalars K) = p ^ (s - 1) * (p - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [idempotentT_eq_avg, idempotentE_eq_avg]
  exact ctx_prim_and_finrank (ctxGr hp hodd (le_trans hs hsr) ht) hs hsr hω hζ hρ hβ hl hi

/-- Theorem 2.4 (`\label{thm 4.3}`, primitivity and ideal dimension in $KSG_r$): for odd prime
$p$, $1 \le s \le r - 1$, $0 \le l < p^{r - s}$, and $\gcd(i, p^s) = 1$,
$T^{(r, s)}_l \mathbb{E}^{(r, s)}_{\rho^i}$ is a primitive idempotent in $KSG_r$ whose generated
left ideal has $K$-dimension $p^{s - 1}(p - 1)$. -/
theorem isPrimitiveIdempotent_idempotentTSG_mul_idempotentESG {K : Type*} [Field K] [CharZero K]
    {p r s : ℕ} (hp : p.Prime) (hodd : Odd p) (hs : 1 ≤ s) (hsr : s ≤ r - 1)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) {ω ζ ρ β : K}
    (hω : IsPrimitiveRoot ω (p ^ r)) (hζ : IsPrimitiveRoot ζ (unitOrder p r))
    (hρ : IsPrimitiveRoot ρ (p ^ s)) (hβ : IsPrimitiveRoot β (p ^ (r - s)))
    {l i : ℕ} (hl : l < p ^ (r - s)) (hi : Nat.Coprime i (p ^ s)) :
    TauCeti.IsPrimitiveIdempotent (idempotentTSG p r s t β l * idempotentESG p r ρ i) ∧
      Module.finrank K
        ((Ideal.span ({idempotentTSG p r s t β l * idempotentESG p r ρ i} :
          Set (MonoidAlgebra K (GroupSGr p r)))).restrictScalars K) = p ^ (s - 1) * (p - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [idempotentTSG_eq_avg, idempotentESG_eq_avg]
  exact ctx_prim_and_finrank (ctxSGr hp hodd (by omega) ht) hs hsr hω hζ hρ hβ hl hi

/-- Full statement of Theorem 2.3 for stratum $1 \le s \le r$ in $KG_r$: the
family $\{T^{(r, s)}_l E^{(r, s)}_{\rho^i} \mid 0 \le l < p^{r - s},\; 1 \le i \le p^s,\;
\gcd(i, p^s) = 1\}$ consists of mutually orthogonal primitive idempotents, mutually $\tau$-conjugate
at each fixed $l$, each generating a left ideal of $K$-dimension $p^{s - 1}(p - 1)$. -/
theorem theorem_primitiveIdempotentsGr {K : Type*} [Field K] [CharZero K] {p r s : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hs : 1 ≤ s) (hsr : s ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) {ω ζ ρ β : K}
    (hω : IsPrimitiveRoot ω (p ^ r)) (hζ : IsPrimitiveRoot ζ (unitOrder p r))
    (hρ : IsPrimitiveRoot ρ (p ^ s)) (hβ : IsPrimitiveRoot β (p ^ (r - s))) :
    let I := Fin (p ^ (r - s)) × {i : ℕ // 1 ≤ i ∧ i ≤ p ^ s ∧ Nat.Coprime i (p ^ s)}
    let e : I → MonoidAlgebra K (GroupGr p r) :=
      fun ⟨l, i⟩ ↦ idempotentT p r s t β l.1 * idempotentE p r ρ i.1
    OrthogonalIdempotents e ∧
      (∀ x : I, TauCeti.IsPrimitiveIdempotent (e x)) ∧
      (∀ (l : Fin (p ^ (r - s)))
        (i₁ i₂ : {i : ℕ // 1 ≤ i ∧ i ≤ p ^ s ∧ Nat.Coprime i (p ^ s)}),
        ∃ z : ℤ, MonoidAlgebra.single (genTau t ^ (-z)) (1 : K) * e (l, i₁) *
          MonoidAlgebra.single (genTau t ^ z) (1 : K) = e (l, i₂)) ∧
      (∀ x : I, Module.finrank K
        ((Ideal.span ({e x} : Set (MonoidAlgebra K (GroupGr p r)))).restrictScalars K) =
          p ^ (s - 1) * (p - 1)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let C := ctxGr hp hodd (le_trans hs hsr) ht
  have hfam := ctx_primitiveIdempotents_family C hs hsr hω hζ hρ hβ
  have hτ : C.τ₀ = genTau t := rfl
  have hg : C.g₀ = genG p r := rfl
  have heq : ∀ l i : ℕ,
      cyclicCharAvg (p ^ (r - s)) (C.τ₀ ^ (p ^ (s - 1) * (p - 1))) (β ^ l) *
        cyclicCharAvg (p ^ r) C.g₀ (ρ ^ i) =
      idempotentT p r s t β l * idempotentE p r ρ i := fun l i ↦ by
    rw [hτ, hg, ← idempotentT_eq_avg, ← idempotentE_eq_avg]
  refine ⟨⟨fun x ↦ ?_, fun x y hne ↦ ?_⟩, fun x ↦ ?_, fun l i₁ i₂ ↦ ?_, fun x ↦ ?_⟩
  · change IsIdempotentElem (idempotentT p r s t β x.1.1 * idempotentE p r ρ x.2.1)
    rw [← heq]; exact hfam.1.idem x
  · change (idempotentT p r s t β x.1.1 * idempotentE p r ρ x.2.1) *
      (idempotentT p r s t β y.1.1 * idempotentE p r ρ y.2.1) = 0
    rw [← heq, ← heq]; exact hfam.1.ortho hne
  · change TauCeti.IsPrimitiveIdempotent (idempotentT p r s t β x.1.1 * idempotentE p r ρ x.2.1)
    rw [← heq]; exact hfam.2.1 x
  · obtain ⟨z, hz⟩ := hfam.2.2.1 l i₁ i₂; refine ⟨z, ?_⟩
    change MonoidAlgebra.single (genTau t ^ (-z)) 1 *
        (idempotentT p r s t β l.1 * idempotentE p r ρ i₁.1) *
        MonoidAlgebra.single (genTau t ^ z) 1 =
      idempotentT p r s t β l.1 * idempotentE p r ρ i₂.1
    rw [← hτ, ← heq l.1 i₁.1, ← heq l.1 i₂.1]; exact hz
  · change Module.finrank K ((Ideal.span (Set.singleton (idempotentT p r s t β x.1.1 *
      idempotentE p r ρ x.2.1))).restrictScalars K) = _
    rw [← heq]; exact hfam.2.2.2 x

/-- Full statement of Theorem 2.4 for stratum $1 \le s \le r - 1$ in $KSG_r$:
the family $\{T^{(r, s)}_l \mathbb{E}^{(r, s)}_{\rho^i} \mid 0 \le l < p^{r - s},\;
1 \le i \le p^s,\; \gcd(i, p^s) = 1\}$ consists of mutually orthogonal primitive idempotents,
mutually $\tau$-conjugate at each fixed $l$, each generating a left ideal of $K$-dimension
$p^{s - 1}(p - 1)$. -/
theorem theorem_primitiveIdempotentsSGr {K : Type*} [Field K] [CharZero K] {p r s : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hs : 1 ≤ s) (hsr : s ≤ r - 1)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) {ω ζ ρ β : K}
    (hω : IsPrimitiveRoot ω (p ^ r)) (hζ : IsPrimitiveRoot ζ (unitOrder p r))
    (hρ : IsPrimitiveRoot ρ (p ^ s)) (hβ : IsPrimitiveRoot β (p ^ (r - s))) :
    let I := Fin (p ^ (r - s)) × {i : ℕ // 1 ≤ i ∧ i ≤ p ^ s ∧ Nat.Coprime i (p ^ s)}
    let e : I → MonoidAlgebra K (GroupSGr p r) :=
      fun ⟨l, i⟩ ↦ idempotentTSG p r s t β l.1 * idempotentESG p r ρ i.1
    OrthogonalIdempotents e ∧
      (∀ x : I, TauCeti.IsPrimitiveIdempotent (e x)) ∧
      (∀ (l : Fin (p ^ (r - s)))
        (i₁ i₂ : {i : ℕ // 1 ≤ i ∧ i ≤ p ^ s ∧ Nat.Coprime i (p ^ s)}),
        ∃ z : ℤ, MonoidAlgebra.single (genTauSG t ^ (-z)) (1 : K) * e (l, i₁) *
          MonoidAlgebra.single (genTauSG t ^ z) (1 : K) = e (l, i₂)) ∧
      (∀ x : I, Module.finrank K
        ((Ideal.span ({e x} : Set (MonoidAlgebra K (GroupSGr p r)))).restrictScalars K) =
          p ^ (s - 1) * (p - 1)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let C := ctxSGr hp hodd (by omega) ht
  have hfam := ctx_primitiveIdempotents_family C hs hsr hω hζ hρ hβ
  have hτ : C.τ₀ = genTauSG t := rfl
  have hg : C.g₀ = genGp p r := rfl
  have heq : ∀ l i : ℕ,
      cyclicCharAvg (p ^ (r - s)) (C.τ₀ ^ (p ^ (s - 1) * (p - 1))) (β ^ l) *
        cyclicCharAvg (p ^ (r - 1)) C.g₀ (ρ ^ i) =
      idempotentTSG p r s t β l * idempotentESG p r ρ i := fun l i ↦ by
    rw [hτ, hg, ← idempotentTSG_eq_avg, ← idempotentESG_eq_avg]
  refine ⟨⟨fun x ↦ ?_, fun x y hne ↦ ?_⟩, fun x ↦ ?_, fun l i₁ i₂ ↦ ?_, fun x ↦ ?_⟩
  · change IsIdempotentElem (idempotentTSG p r s t β x.1.1 * idempotentESG p r ρ x.2.1)
    rw [← heq]; exact hfam.1.idem x
  · change (idempotentTSG p r s t β x.1.1 * idempotentESG p r ρ x.2.1) *
      (idempotentTSG p r s t β y.1.1 * idempotentESG p r ρ y.2.1) = 0
    rw [← heq, ← heq]; exact hfam.1.ortho hne
  · change TauCeti.IsPrimitiveIdempotent
      (idempotentTSG p r s t β x.1.1 * idempotentESG p r ρ x.2.1)
    rw [← heq]; exact hfam.2.1 x
  · obtain ⟨z, hz⟩ := hfam.2.2.1 l i₁ i₂; refine ⟨z, ?_⟩
    change MonoidAlgebra.single (genTauSG t ^ (-z)) 1 *
        (idempotentTSG p r s t β l.1 * idempotentESG p r ρ i₁.1) *
        MonoidAlgebra.single (genTauSG t ^ z) 1 =
      idempotentTSG p r s t β l.1 * idempotentESG p r ρ i₂.1
    rw [← hτ, ← heq l.1 i₁.1, ← heq l.1 i₂.1]; exact hz
  · change Module.finrank K ((Ideal.span (Set.singleton (idempotentTSG p r s t β x.1.1 *
      idempotentESG p r ρ x.2.1))).restrictScalars K) = _
    rw [← heq]; exact hfam.2.2.2 x

/-! ### Part 4: Non-Vacuity Instantiation -/

/-- Non-vacuity witness over $\mathbb{C}$ for $p = 3, r = 2$: all hypotheses of Theorems 2.3–2.6
are jointly satisfied for both $G_2$ ($s = 1, 2$) and $SG_2$ ($s = 1$). -/
theorem nonvacuity_complex_p3_r2 :
    ∃ (t : (ZMod (3 ^ 2))ˣ) (ω ζ ρ₁ β₁ ρ₂ β₂ : ℂ) (i₀ i₁ : Fin (stratumDim 3 1)),
      i₀ ≠ i₁ ∧ orderOf t = unitOrder 3 2 ∧ IsPrimitiveRoot ω (3 ^ 2) ∧
      IsPrimitiveRoot ζ (unitOrder 3 2) ∧ IsPrimitiveRoot ρ₁ (3 ^ 1) ∧
      IsPrimitiveRoot β₁ (3 ^ (2 - 1)) ∧ IsPrimitiveRoot ρ₂ (3 ^ 2) ∧
      IsPrimitiveRoot β₂ (3 ^ (2 - 2)) ∧
      TauCeti.IsPrimitiveIdempotent (idempotentT 3 2 1 t β₁ 0 * idempotentE 3 2 ρ₁ 1) ∧
      TauCeti.IsPrimitiveIdempotent (idempotentTSG 3 2 1 t β₁ 0 * idempotentESG 3 2 ρ₁ 1) ∧
      matrixUnitGr 3 2 1 t ρ₁ β₁ 0 i₀ i₁ * matrixUnitGr 3 2 1 t ρ₁ β₁ 0 i₁ i₀ =
        matrixUnitGr 3 2 1 t ρ₁ β₁ 0 i₀ i₀ := by
  have hp : Nat.Prime 3 := by decide
  have hodd : Odd 3 := ⟨1, rfl⟩
  obtain ⟨t, ht⟩ := exists_unitGenerator hp hodd (by decide : 1 ≤ 2)
  have hdim : stratumDim 3 1 = 2 := stratumDim_of_pos 3 le_rfl
  let i₀ : Fin (stratumDim 3 1) := ⟨0, by omega⟩
  let i₁ : Fin (stratumDim 3 1) := ⟨1, by omega⟩
  let ω := Complex.exp (2 * Real.pi * Complex.I / (9 : ℕ))
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (6 : ℕ))
  let ρ₁ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  have hω : IsPrimitiveRoot ω (3 ^ 2) := Complex.isPrimitiveRoot_exp 9 (by decide)
  have hζ : IsPrimitiveRoot ζ (unitOrder 3 2) := by
    rw [show unitOrder 3 2 = 6 by rw [unitOrder_def]; norm_num]
    exact Complex.isPrimitiveRoot_exp 6 (by decide)
  have hρ₁ : IsPrimitiveRoot ρ₁ (3 ^ 1) := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hmat : matrixUnitGr 3 2 1 t ρ₁ ρ₁ 0 i₀ i₁ * matrixUnitGr 3 2 1 t ρ₁ ρ₁ 0 i₁ i₀ =
      matrixUnitGr 3 2 1 t ρ₁ ρ₁ 0 i₀ i₀ := by
    simpa using matrixUnitGr_mul_same hp hodd le_rfl (by decide) ht hρ₁ hρ₁
      (by decide : 0 < 3 ^ (2 - 1)) i₀ i₁ i₁ i₀
  refine ⟨t, ω, ζ, ρ₁, ρ₁, ω, 1, i₀, i₁, fun h ↦ by injection h with hv; omega,
    ht, hω, hζ, hρ₁, hρ₁, hω, by simp,
    (isPrimitiveIdempotent_idempotentT_mul_idempotentE hp hodd le_rfl (by decide) ht
      hω hζ hρ₁ hρ₁ (by decide) (by decide)).1,
    (isPrimitiveIdempotent_idempotentTSG_mul_idempotentESG hp hodd le_rfl (by decide) ht
      hω hζ hρ₁ hρ₁ (by decide) (by decide)).1,
    hmat⟩

end Papers.arxiv_2507_00580
