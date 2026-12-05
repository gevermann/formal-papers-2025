module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Jin, Yael Kirkpatrick, Michał Stawarz,
   Virginia Vassilevska Williams, "Improved Additive Approximation Algorithms for APSP",
   arXiv:2511.04775, https://arxiv.org/abs/2511.04775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04775.Defs
public import Papers.arxiv_2511_04775.MinPlus
import CslibFrontier.Foundations.NumberTheory.PrimeWindow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Polynomial Matrix Multiplication and Prime Windows for Lemma 3.4

Foundational components for **Lemma 3.4** (`lem:minplusgroups`, `main.tex:508-618`):

* 2D-DFT bivariate polynomial matrix multiplication `bivarPolyMulProg` via `MatrixOp.rectMatMul`,
* Explicit prime sampling window `[primeWindowHalf q U, 2 * primeWindowHalf q U)` with lower bound
  `≥ 14 * q * (Nat.log 2 (4 * U + 10) + 1)` from `PrimeWindow`,
* Group-index bijection helpers `(Fin h × Fin d) ≃ Fin (h * d)`.

## Main definitions

* `Papers.arxiv_2511_04775.bivarPolyMulProg`: 2D-DFT bivariate polynomial matrix product.
* `Papers.arxiv_2511_04775.kPrime`, `primeWindowHalf`, `primeWindowSet`: prime sampling window.
* `Papers.arxiv_2511_04775.grpIdx`, `locIdx`, `flatIdx`: group-index maps.

## Main results

* `Papers.arxiv_2511_04775.eval_bivarPolyMulProg`, `cost_bivarPolyMulProg`.
* `Papers.arxiv_2511_04775.primeWindowSet_card_ge`, `primeWindowSet_mem_spec`,
  `primeWindowSet_nonempty`.
-/

public section

namespace Papers.arxiv_2511_04775

open Cslib Finset

/-! ### Bivariate polynomial matrix multiplication via 2D-DFT -/

section BivarPolyMul

/-- Bivariate polynomial matrix product
`∑_k x^{(Ax[i,k] + Bx[k,j]) mod p} y^{Ay[i,k] + By[k,j]}` using `p * My` calls to
`MatrixOp.rectMatMul m₁ m₂ m₃` via 2D discrete Fourier transform. -/
noncomputable def bivarPolyMulProg {n₁ n₂ n₃ : ℕ} (m₁ m₂ m₃ p My : ℕ)
    (Ax : Fin m₁ → Fin m₂ → Fin p) (Ay : Fin m₁ → Fin m₂ → Fin My)
    (Bx : Fin m₂ → Fin m₃ → Fin p) (By : Fin m₂ → Fin m₃ → Fin My) :
    MatrixProg n₁ n₂ n₃ (Fin m₁ → Fin m₃ → Fin p → Fin My → ℂ) := do
  let pairs : List (Fin p × Fin My) :=
    (List.finRange p).flatMap fun a => (List.finRange My).map fun b => (a, b)
  let evals ← runMatrixProgList (pairs.map fun ab =>
    FreeM.lift (.rectMatMul m₁ m₂ m₃
      (Matrix.of fun i k =>
        rootOfUnity p ((ab.1.val : ℤ) * (Ax i k).val) *
        rootOfUnity My ((ab.2.val : ℤ) * (Ay i k).val))
      (Matrix.of fun k j =>
        rootOfUnity p ((ab.1.val : ℤ) * (Bx k j).val) *
        rootOfUnity My ((ab.2.val : ℤ) * (By k j).val))))
  MatrixProg.charge
    (p * My * (m₁ * m₂ + m₂ * m₃ + m₁ * m₃) * (Nat.log 2 (p * My + 2) + 1))
  pure fun i j rx ty =>
    (((p : ℂ) * (My : ℂ))⁻¹) * ∑ a : Fin p, ∑ b : Fin My,
      (evals.getD (a.val * My + b.val) 0) i j *
        rootOfUnity p (-((a.val : ℤ) * (rx.val : ℤ))) *
        rootOfUnity My (-((b.val : ℤ) * (ty.val : ℤ)))

/-- Indexing into the flattened Cartesian product of two `List.finRange` lists. -/
theorem getElem_flatMap_finRange {p My : ℕ} (a : Fin p) (b : Fin My) :
    let pairs := (List.finRange p).flatMap fun x => (List.finRange My).map fun y => (x, y)
    a.val * My + b.val < pairs.length ∧ pairs[a.val * My + b.val]? = some (a, b) := by
  intro pairs
  have hlen : pairs.length = p * My := by
    simp only [pairs, List.length_flatMap, List.length_map, List.length_finRange]
    have hrep : (List.finRange p).map (fun _ : Fin p => My) = List.replicate p My := by
      apply List.ext_getElem (by simp)
      intro _ _ _; simp
    rw [hrep, List.sum_replicate, smul_eq_mul]
  have hlt : a.val * My + b.val < p * My := by
    have ha : a.val + 1 ≤ p := a.isLt
    have hb : b.val < My := b.isLt
    nlinarith
  refine ⟨by rw [hlen]; exact hlt, ?_⟩
  have haux : ∀ (l : List (Fin p)) (idx : ℕ) (hidx : idx < l.length) (b : Fin My),
      (l.flatMap fun x => (List.finRange My).map fun y => (x, y))[idx * My + b.val]? =
        some (l[idx], b) := by
    intro l
    induction l with
    | nil => intro idx hidx; simp at hidx
    | cons x xs ih =>
      intro idx hidx b
      simp only [List.flatMap_cons]
      cases idx with
      | zero =>
        simp only [zero_mul, zero_add, List.getElem_cons_zero]
        have hb : b.val < ((List.finRange My).map fun y => (x, y)).length := by simp
        rw [List.getElem?_append_left hb, List.getElem?_eq_getElem hb]
        simp
      | succ k =>
        have hge : ((List.finRange My).map fun y => (x, y)).length ≤ (k + 1) * My + b.val := by
          simp only [List.length_map, List.length_finRange]
          nlinarith
        rw [List.getElem?_append_right hge]
        have hsub : (k + 1) * My + b.val - ((List.finRange My).map fun y => (x, y)).length =
            k * My + b.val := by
          simp only [List.length_map, List.length_finRange]
          rw [Nat.succ_mul, Nat.add_right_comm, Nat.add_sub_cancel]
        rw [hsub]
        have hk : k < xs.length := by simpa using hidx
        simpa using ih k hk b
  have hres := haux (List.finRange p) a.val (by simp) b
  simpa [pairs] using hres

/-- Exact bivariate coefficient recovery for `bivarPolyMulProg` when all `y`-sums are `< My`. -/
theorem eval_bivarPolyMulProg {n₁ n₂ n₃ m₁ m₂ m₃ p My : ℕ}
    (Atop : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (Btop : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ))
    (hp : 1 ≤ p) (hMy : 1 ≤ My)
    (Ax : Fin m₁ → Fin m₂ → Fin p) (Ay : Fin m₁ → Fin m₂ → Fin My)
    (Bx : Fin m₂ → Fin m₃ → Fin p) (By : Fin m₂ → Fin m₃ → Fin My)
    (hboundY : ∀ i k j, (Ay i k).val + (By k j).val < My)
    (i : Fin m₁) (j : Fin m₃) (rx : Fin p) (ty : Fin My) :
    (bivarPolyMulProg (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) m₁ m₂ m₃ p My Ax Ay Bx By).eval
      (matrixOracle Atop Btop) i j rx ty =
      ((Finset.univ.filter fun k : Fin m₂ =>
        ((Ax i k).val + (Bx k j).val) % p = rx.val ∧
        (Ay i k).val + (By k j).val = ty.val).card : ℂ) := by
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMyc : (My : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [bivarPolyMulProg, FreeM.eval_bind, FreeM.eval_pure, eval_runMatrixProgList,
    List.map_map]
  set pairs := (List.finRange p).flatMap fun a => (List.finRange My).map fun b => (a, b)
  have hget : ∀ (a : Fin p) (b : Fin My),
      (pairs.map ((fun prog => prog.eval (matrixOracle Atop Btop)) ∘ fun ab =>
        FreeM.lift (MatrixOp.rectMatMul m₁ m₂ m₃
          (Matrix.of fun i k =>
            rootOfUnity p ((ab.1.val : ℤ) * (Ax i k).val) *
            rootOfUnity My ((ab.2.val : ℤ) * (Ay i k).val))
          (Matrix.of fun k j =>
            rootOfUnity p ((ab.1.val : ℤ) * (Bx k j).val) *
            rootOfUnity My ((ab.2.val : ℤ) * (By k j).val))))).getD
        (a.val * My + b.val) 0 i j =
      ∑ k : Fin m₂,
        (rootOfUnity p ((a.val : ℤ) * (Ax i k).val) *
         rootOfUnity My ((b.val : ℤ) * (Ay i k).val)) *
        (rootOfUnity p ((a.val : ℤ) * (Bx k j).val) *
         rootOfUnity My ((b.val : ℤ) * (By k j).val)) := by
    intro a b
    have hidx := getElem_flatMap_finRange a b
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hidx.2]
    simp [FreeM.eval_lift, matrixOracle_rectMatMul, Matrix.mul_apply]
  simp_rw [hget]
  have hswap : (∑ a : Fin p, ∑ b : Fin My,
      (∑ k : Fin m₂,
        (rootOfUnity p ((a.val : ℤ) * (Ax i k).val) *
         rootOfUnity My ((b.val : ℤ) * (Ay i k).val)) *
        (rootOfUnity p ((a.val : ℤ) * (Bx k j).val) *
         rootOfUnity My ((b.val : ℤ) * (By k j).val))) *
        rootOfUnity p (-((a.val : ℤ) * (rx.val : ℤ))) *
        rootOfUnity My (-((b.val : ℤ) * (ty.val : ℤ)))) =
      ∑ k : Fin m₂,
        (∑ a : Fin p, rootOfUnity p ((a.val : ℤ) * ((((Ax i k).val + (Bx k j).val : ℕ) : ℤ) -
          (rx.val : ℤ)))) *
        (∑ b : Fin My, rootOfUnity My ((b.val : ℤ) * ((((Ay i k).val + (By k j).val : ℕ) : ℤ) -
          (ty.val : ℤ)))) := by
    have h1 : ∀ (a : Fin p) (b : Fin My),
        (∑ k : Fin m₂,
          (rootOfUnity p ((a.val : ℤ) * (Ax i k).val) *
           rootOfUnity My ((b.val : ℤ) * (Ay i k).val)) *
          (rootOfUnity p ((a.val : ℤ) * (Bx k j).val) *
           rootOfUnity My ((b.val : ℤ) * (By k j).val))) *
          rootOfUnity p (-((a.val : ℤ) * (rx.val : ℤ))) *
          rootOfUnity My (-((b.val : ℤ) * (ty.val : ℤ))) =
        ∑ k : Fin m₂,
          rootOfUnity p ((a.val : ℤ) * ((((Ax i k).val + (Bx k j).val : ℕ) : ℤ) - (rx.val : ℤ))) *
          rootOfUnity My ((b.val : ℤ) *
            ((((Ay i k).val + (By k j).val : ℕ) : ℤ) - (ty.val : ℤ))) := by
      intro a b
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpx : rootOfUnity p ((a.val : ℤ) * (Ax i k).val) *
          rootOfUnity p ((a.val : ℤ) * (Bx k j).val) *
          rootOfUnity p (-((a.val : ℤ) * (rx.val : ℤ))) =
          rootOfUnity p ((a.val : ℤ) *
            ((((Ax i k).val + (Bx k j).val : ℕ) : ℤ) - (rx.val : ℤ))) := by
        rw [← rootOfUnity_add, ← rootOfUnity_add]; congr 1; push_cast; ring
      have hpy : rootOfUnity My ((b.val : ℤ) * (Ay i k).val) *
          rootOfUnity My ((b.val : ℤ) * (By k j).val) *
          rootOfUnity My (-((b.val : ℤ) * (ty.val : ℤ))) =
          rootOfUnity My ((b.val : ℤ) *
            ((((Ay i k).val + (By k j).val : ℕ) : ℤ) - (ty.val : ℤ))) := by
        rw [← rootOfUnity_add, ← rootOfUnity_add]; congr 1; push_cast; ring
      calc ((rootOfUnity p ((a.val : ℤ) * (Ax i k).val) *
              rootOfUnity My ((b.val : ℤ) * (Ay i k).val)) *
            (rootOfUnity p ((a.val : ℤ) * (Bx k j).val) *
              rootOfUnity My ((b.val : ℤ) * (By k j).val))) *
            rootOfUnity p (-((a.val : ℤ) * (rx.val : ℤ))) *
            rootOfUnity My (-((b.val : ℤ) * (ty.val : ℤ)))
          = (rootOfUnity p ((a.val : ℤ) * (Ax i k).val) *
              rootOfUnity p ((a.val : ℤ) * (Bx k j).val) *
              rootOfUnity p (-((a.val : ℤ) * (rx.val : ℤ)))) *
            (rootOfUnity My ((b.val : ℤ) * (Ay i k).val) *
              rootOfUnity My ((b.val : ℤ) * (By k j).val) *
              rootOfUnity My (-((b.val : ℤ) * (ty.val : ℤ)))) := by ring
        _ = _ := by rw [hpx, hpy]
    simp_rw [h1]
    calc ∑ a : Fin p, ∑ b : Fin My, ∑ k : Fin m₂,
          rootOfUnity p ((a.val : ℤ) * ((((Ax i k).val + (Bx k j).val : ℕ) : ℤ) - (rx.val : ℤ))) *
          rootOfUnity My ((b.val : ℤ) * ((((Ay i k).val + (By k j).val : ℕ) : ℤ) - (ty.val : ℤ)))
        = ∑ a : Fin p, ∑ k : Fin m₂, ∑ b : Fin My,
          rootOfUnity p ((a.val : ℤ) * ((((Ax i k).val + (Bx k j).val : ℕ) : ℤ) - (rx.val : ℤ))) *
          rootOfUnity My ((b.val : ℤ) *
            ((((Ay i k).val + (By k j).val : ℕ) : ℤ) - (ty.val : ℤ))) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ k : Fin m₂, ∑ a : Fin p, ∑ b : Fin My,
          rootOfUnity p ((a.val : ℤ) * ((((Ax i k).val + (Bx k j).val : ℕ) : ℤ) - (rx.val : ℤ))) *
          rootOfUnity My ((b.val : ℤ) * ((((Ay i k).val + (By k j).val : ℕ) : ℤ) - (ty.val : ℤ))) :=
            Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
  rw [hswap, Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_rootOfUnity_eq_ite hp, sum_rootOfUnity_eq_ite hMy]
  have hx_iff : (p : ℤ) ∣ ((((Ax i k).val + (Bx k j).val : ℕ) : ℤ) - (rx.val : ℤ)) ↔
      ((Ax i k).val + (Bx k j).val) % p = rx.val := by
    have hmod := Int.modEq_iff_dvd (a := (rx.val : ℤ))
      (b := (((Ax i k).val + (Bx k j).val : ℕ) : ℤ)) (n := (p : ℤ))
    rw [← hmod, Int.ModEq]
    have hrx : (rx.val : ℤ) % (p : ℤ) = (rx.val : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast rx.isLt)
    rw [hrx]
    have hcast : (((Ax i k).val + (Bx k j).val : ℕ) : ℤ) % (p : ℤ) =
        ((((Ax i k).val + (Bx k j).val) % p : ℕ) : ℤ) := by
      exact_mod_cast (Int.natCast_emod ((Ax i k).val + (Bx k j).val) p).symm
    rw [hcast]
    constructor
    · intro h; exact_mod_cast h.symm
    · intro h; exact_mod_cast h.symm
  have hy_iff : (My : ℤ) ∣ ((((Ay i k).val + (By k j).val : ℕ) : ℤ) - (ty.val : ℤ)) ↔
      (Ay i k).val + (By k j).val = ty.val := by
    constructor
    · rintro ⟨q, hq⟩
      have h1 : (((Ay i k).val + (By k j).val : ℕ) : ℤ) < My := by
        exact_mod_cast hboundY i k j
      have h2 : (ty.val : ℤ) < My := by exact_mod_cast ty.isLt
      have h3 : (1 : ℤ) ≤ My := by exact_mod_cast hMy
      have hq0 : q = 0 := by nlinarith
      subst hq0; omega
    · intro heq; rw [heq, sub_self]; exact dvd_zero _
  by_cases hx : ((Ax i k).val + (Bx k j).val) % p = rx.val <;>
    by_cases hy : (Ay i k).val + (By k j).val = ty.val
  · rw [ite_eq_left (hx_iff.mpr hx), ite_eq_left (hy_iff.mpr hy), ite_eq_left ⟨hx, hy⟩]
    simp only [Nat.cast_one]
    field_simp [hpc, hMyc]
  · rw [ite_eq_left (hx_iff.mpr hx), ite_eq_right (mt hy_iff.mp hy), ite_eq_right (fun h => hy h.2)]
    simp
  · rw [ite_eq_right (mt hx_iff.mp hx), ite_eq_left (hy_iff.mpr hy), ite_eq_right (fun h => hx h.1)]
    simp
  · rw [ite_eq_right (mt hx_iff.mp hx), ite_eq_right (mt hy_iff.mp hy),
      ite_eq_right (fun h => hx h.1)]
    simp

/-- Cost of `bivarPolyMulProg`. -/
theorem cost_bivarPolyMulProg {n₁ n₂ n₃ m₁ m₂ m₃ p My : ℕ}
    (Atop : Matrix (Fin n₁) (Fin n₂) (WithTop ℤ)) (Btop : Matrix (Fin n₂) (Fin n₃) (WithTop ℤ))
    (Ax : Fin m₁ → Fin m₂ → Fin p) (Ay : Fin m₁ → Fin m₂ → Fin My)
    (Bx : Fin m₂ → Fin m₃ → Fin p) (By : Fin m₂ → Fin m₃ → Fin My) :
    (bivarPolyMulProg (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) m₁ m₂ m₃ p My Ax Ay Bx By).cost
      (matrixOracle Atop Btop) matrixWeight =
      p * My * rectMatMulSize ℂ m₁ m₂ m₃ +
      p * My * (m₁ * m₂ + m₂ * m₃ + m₁ * m₃) * (Nat.log 2 (p * My + 2) + 1) := by
  simp only [bivarPolyMulProg, FreeM.cost_bind, FreeM.cost_pure, cost_runMatrixProgList,
    cost_matrixCharge, List.map_map, add_zero]
  set pairs := (List.finRange p).flatMap fun a => (List.finRange My).map fun b => (a, b)
  have hlen : pairs.length = p * My := by
    simp only [pairs, List.length_flatMap, List.length_map, List.length_finRange]
    have hrep : (List.finRange p).map (fun _ : Fin p => My) = List.replicate p My := by
      apply List.ext_getElem (by simp)
      intro _ _ _; simp
    rw [hrep, List.sum_replicate, smul_eq_mul]
  have hrep : pairs.map ((fun prog => prog.cost (matrixOracle Atop Btop) matrixWeight) ∘ fun ab =>
      FreeM.lift (MatrixOp.rectMatMul m₁ m₂ m₃
        (Matrix.of fun i k =>
          rootOfUnity p ((ab.1.val : ℤ) * (Ax i k).val) *
          rootOfUnity My ((ab.2.val : ℤ) * (Ay i k).val))
        (Matrix.of fun k j =>
          rootOfUnity p ((ab.1.val : ℤ) * (Bx k j).val) *
          rootOfUnity My ((ab.2.val : ℤ) * (By k j).val)))) =
      List.replicate (p * My) (rectMatMulSize ℂ m₁ m₂ m₃) := by
    apply List.ext_getElem (by simp [hlen])
    intro idx _ _
    simp [FreeM.cost_lift, matrixWeight_rectMatMul]
  rw [hrep, List.sum_replicate, smul_eq_mul]

end BivarPolyMul

/-! ### Prime window construction and density lower bound -/

section PrimeWindowSelection

/-- Universal positive constant `cPrime` from `Nat.exists_forall_mul_div_log_le_card_primes`. -/
private noncomputable def cPrime : ℝ :=
  Classical.choose Nat.exists_forall_mul_div_log_le_card_primes

private theorem cPrime_spec :
    0 < cPrime ∧ ∀ x : ℝ, 4 ≤ x → ∀ S : Finset ℕ,
      (∀ p : ℕ, p.Prime → x / 2 ≤ (p : ℝ) → (p : ℝ) < x → p ∈ S) →
      cPrime * (x / Real.log x) ≤ (S.card : ℝ) :=
  Classical.choose_spec Nat.exists_forall_mul_div_log_le_card_primes

/-- Explicit integer constant `kPrime ≥ 1 / cPrime` used to size the prime sampling window. -/
noncomputable def kPrime : ℕ := Nat.ceil (1 / cPrime) + 1

private theorem one_le_kPrime_mul_cPrime : (1 : ℝ) ≤ (kPrime : ℝ) * cPrime := by
  have hc : 0 < cPrime := cPrime_spec.1
  have h1 : 1 / cPrime ≤ (kPrime : ℝ) := by
    have := Nat.le_ceil (1 / cPrime)
    dsimp only [kPrime]; push_cast; linarith
  have h2 := (div_le_iff₀ hc).mp h1
  linarith

/-- Half-width `Y` of the prime sampling window `[Y, 2 * Y)` for Lemma 3.4. -/
noncomputable def primeWindowHalf (q U : ℕ) : ℕ :=
  let B := Nat.log 2 (4 * U + 10) + 1
  let M0 := max 8 (14 * kPrime * q * B)
  M0 * (Nat.log 2 M0 + 2)

/-- Explicit upper bound on `2 * primeWindowHalf q U` showing it is
$O(q \cdot \mathrm{polylog}(U, q))$. -/
theorem two_mul_primeWindowHalf_le (q U : ℕ) :
    2 * primeWindowHalf q U ≤
      2 * max 8 (14 * kPrime * q * (Nat.log 2 (4 * U + 10) + 1)) *
        (Nat.log 2 (max 8 (14 * kPrime * q * (Nat.log 2 (4 * U + 10) + 1))) + 2) := by
  dsimp only [primeWindowHalf]
  exact (Nat.mul_assoc _ _ _).ge

/-- The finite set of primes in `[primeWindowHalf q U, 2 * primeWindowHalf q U)`. -/
noncomputable def primeWindowSet (q U : ℕ) : Finset ℕ :=
  (Finset.Ico (primeWindowHalf q U) (2 * primeWindowHalf q U)).filter Nat.Prime

theorem primeWindowSet_mem_spec {q U p : ℕ} (hp : p ∈ primeWindowSet q U) :
    p.Prime ∧ 7 ≤ p ∧ p < 2 * primeWindowHalf q U := by
  simp only [primeWindowSet, Finset.mem_filter, Finset.mem_Ico] at hp
  have hY : 16 ≤ primeWindowHalf q U := by
    dsimp only [primeWindowHalf]
    set M0 := max 8 (14 * kPrime * q * (Nat.log 2 (4 * U + 10) + 1))
    have hM : 8 ≤ M0 := le_max_left _ _
    have hL : 2 ≤ Nat.log 2 M0 + 2 := by omega
    nlinarith
  exact ⟨hp.2, by omega, hp.1.2⟩

theorem primeWindowSet_card_ge (q U : ℕ) :
    14 * q * (Nat.log 2 (4 * U + 10) + 1) ≤ (primeWindowSet q U).card := by
  set B := Nat.log 2 (4 * U + 10) + 1
  set M0 := max 8 (14 * kPrime * q * B)
  set L0 := Nat.log 2 M0 + 2
  set Y := primeWindowHalf q U
  have hYeq : Y = M0 * L0 := rfl
  have hM8 : 8 ≤ M0 := le_max_left _ _
  have hM_ge : 14 * kPrime * q * B ≤ M0 := le_max_right _ _
  have hL0_pos : 2 ≤ L0 := by omega
  have hL0_le : L0 ≤ 2 * M0 := by
    have hlog : Nat.log 2 M0 < M0 := Nat.log_lt_self 2 (by omega)
    omega
  have hX_ge4 : (4 : ℝ) ≤ (2 * Y : ℕ) := by
    have : 4 ≤ 2 * Y := by rw [hYeq]; nlinarith
    exact_mod_cast this
  have hcontains : ∀ p : ℕ, p.Prime → ((2 * Y : ℕ) : ℝ) / 2 ≤ (p : ℝ) →
      (p : ℝ) < ((2 * Y : ℕ) : ℝ) → p ∈ primeWindowSet q U := by
    intro p hpr hlo hhi
    simp only [primeWindowSet, Finset.mem_filter, Finset.mem_Ico]
    have hlo' : (Y : ℝ) ≤ (p : ℝ) := by
      have : ((2 * Y : ℕ) : ℝ) / 2 = (Y : ℝ) := by push_cast; ring
      linarith
    exact ⟨⟨by exact_mod_cast hlo', by exact_mod_cast hhi⟩, hpr⟩
  have hcount := cPrime_spec.2 ((2 * Y : ℕ) : ℝ) hX_ge4 (primeWindowSet q U) hcontains
  have hX_lt_pow : 2 * Y < 2 ^ (2 * L0) := by
    have h2M_lt : 2 * M0 < 2 ^ L0 := by
      have h1 : M0 < 2 ^ (Nat.log 2 M0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) M0
      have h2 : 2 ^ L0 = 2 * 2 ^ (Nat.log 2 M0 + 1) := by
        dsimp only [L0]; rw [show Nat.log 2 M0 + 2 = (Nat.log 2 M0 + 1) + 1 by omega, pow_succ]
        ring
      omega
    have hsq : (2 * M0) * (2 * M0) < (2 ^ L0) * (2 ^ L0) :=
      Nat.mul_lt_mul'' h2M_lt h2M_lt
    have hpow2 : (2 ^ L0) * (2 ^ L0) = 2 ^ (2 * L0) := by
      rw [← pow_add]; congr 1; omega
    have h2Y_le : 2 * Y ≤ (2 * M0) * (2 * M0) := by
      rw [hYeq]
      nlinarith
    omega
  have hlogX_le : Real.log ((2 * Y : ℕ) : ℝ) ≤ 2 * (L0 : ℝ) := by
    have hpos : (0 : ℝ) < ((2 * Y : ℕ) : ℝ) := by linarith
    have hltR : ((2 * Y : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * L0) := by exact_mod_cast hX_lt_pow.le
    have h1 := Real.log_le_log hpos hltR
    rw [Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnn : (0 : ℝ) ≤ ((2 * L0 : ℕ) : ℝ) := by positivity
    calc Real.log ((2 * Y : ℕ) : ℝ) ≤ ((2 * L0 : ℕ) : ℝ) * Real.log 2 := h1
      _ ≤ ((2 * L0 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 hnn
      _ = 2 * (L0 : ℝ) := by push_cast; ring
  have hlogX_pos : 0 < Real.log ((2 * Y : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hdiv_ge : (M0 : ℝ) ≤ ((2 * Y : ℕ) : ℝ) / Real.log ((2 * Y : ℕ) : ℝ) := by
    rw [le_div_iff₀ hlogX_pos]
    have hXY : ((2 * Y : ℕ) : ℝ) = (M0 : ℝ) * (2 * (L0 : ℝ)) := by
      rw [hYeq]; push_cast; ring
    calc (M0 : ℝ) * Real.log ((2 * Y : ℕ) : ℝ)
        ≤ (M0 : ℝ) * (2 * (L0 : ℝ)) := mul_le_mul_of_nonneg_left hlogX_le (by positivity)
      _ = ((2 * Y : ℕ) : ℝ) := hXY.symm
  have hcardR : (14 * q * B : ℝ) ≤ ((primeWindowSet q U).card : ℝ) := by
    have hM0_R : (14 * kPrime * q * B : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast hM_ge
    have hkc := one_le_kPrime_mul_cPrime
    calc (14 * q * B : ℝ) = 1 * (14 * q * B : ℝ) := by ring
      _ ≤ ((kPrime : ℝ) * cPrime) * (14 * q * B : ℝ) :=
          mul_le_mul_of_nonneg_right hkc (by positivity)
      _ = cPrime * (14 * kPrime * q * B : ℝ) := by ring
      _ ≤ cPrime * (M0 : ℝ) := mul_le_mul_of_nonneg_left hM0_R cPrime_spec.1.le
      _ ≤ cPrime * (((2 * Y : ℕ) : ℝ) / Real.log ((2 * Y : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_ge cPrime_spec.1.le
      _ ≤ ((primeWindowSet q U).card : ℝ) := hcount
  exact_mod_cast hcardR

theorem primeWindowSet_nonempty (q U : ℕ) : (primeWindowSet q U).Nonempty := by
  have hY : 16 ≤ primeWindowHalf q U := by
    dsimp only [primeWindowHalf]
    set M0 := max 8 (14 * kPrime * q * (Nat.log 2 (4 * U + 10) + 1))
    have hM : 8 ≤ M0 := le_max_left _ _
    have hL : 2 ≤ Nat.log 2 M0 + 2 := by omega
    nlinarith
  obtain ⟨p, hpr, hlo, hhi⟩ := Nat.exists_prime_half_le_and_lt ((2 * primeWindowHalf q U : ℕ) : ℝ)
    (by exact_mod_cast (by omega : 4 ≤ 2 * primeWindowHalf q U))
  refine ⟨p, ?_⟩
  simp only [primeWindowSet, Finset.mem_filter, Finset.mem_Ico]
  have hlo' : (primeWindowHalf q U : ℝ) ≤ (p : ℝ) := by
    have : ((2 * primeWindowHalf q U : ℕ) : ℝ) / 2 = (primeWindowHalf q U : ℝ) := by
      push_cast; ring
    linarith
  exact ⟨⟨by exact_mod_cast hlo', by exact_mod_cast hhi⟩, hpr⟩

end PrimeWindowSelection

/-! ### Group-index bijection helpers `(Fin h × Fin d) ≃ Fin (h * d)` -/

section GroupIndexHelpers

/-- Group index `i / d` for `i : Fin (h * d)`. -/
@[expose] def grpIdx {h d : ℕ} (i : Fin (h * d)) : Fin h :=
  ⟨i.val / d, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm h d))⟩

/-- Numerical value of `grpIdx i`. -/
theorem grpIdx_val {h d : ℕ} (i : Fin (h * d)) : (grpIdx i).val = i.val / d := rfl

/-- Local index `i % d` within its group for `i : Fin (h * d)` when `1 ≤ d`. -/
@[expose] def locIdx {h d : ℕ} (hd : 1 ≤ d) (i : Fin (h * d)) : Fin d :=
  ⟨i.val % d, Nat.mod_lt i.val hd⟩

/-- Combine group index `g : Fin h` and local offset `t : Fin d` into `Fin (h * d)`. -/
@[expose] def flatIdx {h d : ℕ} (g : Fin h) (t : Fin d) : Fin (h * d) :=
  ⟨g.val * d + t.val, by
    have hg : g.val + 1 ≤ h := g.isLt
    have ht : t.val < d := t.isLt
    nlinarith⟩

theorem flatIdx_grpIdx_locIdx {h d : ℕ} (hd : 1 ≤ d) (i : Fin (h * d)) :
    flatIdx (grpIdx i) (locIdx hd i) = i := by
  ext
  simp only [flatIdx, grpIdx, locIdx]
  rw [mul_comm]
  exact Nat.div_add_mod i.val d

theorem grpIdx_flatIdx {h d : ℕ} (hd : 1 ≤ d) (g : Fin h) (t : Fin d) :
    grpIdx (flatIdx g t) = g := by
  ext
  simp only [grpIdx, flatIdx]
  rw [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt t.isLt, add_zero]

theorem locIdx_flatIdx {h d : ℕ} (hd : 1 ≤ d) (g : Fin h) (t : Fin d) :
    locIdx hd (flatIdx g t) = t := by
  ext
  simp only [locIdx, flatIdx]
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]

end GroupIndexHelpers

end Papers.arxiv_2511_04775
