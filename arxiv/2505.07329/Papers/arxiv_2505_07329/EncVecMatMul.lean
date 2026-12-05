module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Frery, Roman Bredehoft, Jakub
   Klemsa, Arthur Meyre, Andrei Stoian, "Private LoRA Fine-tuning of Open-Source LLMs with
   Homomorphic Encryption", arXiv:2505.07329, https://arxiv.org/abs/2505.07329. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2505_07329.RLWE
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Encrypted Vector -- Clear Matrix Multiplication & GPU Batched KeySwitching

Formalizes Sections 4.3 (`Encrypted Vector -- Clear Matrix Multiplication`, `main.tex:222-247`)
and 4.5 (`GPU Implementation`, `main.tex:280-302`) of arXiv:2505.07329:
* Zero-padded input block encoding `encodeInputBlock` and reverse-order weight block encoding
  `encodeWeightBlockRev` (`main.tex:227, 235`);
* Exactness of the `(N - 1)`-th negacyclic product coefficient and multi-block inner-product
  recovery `sum_coeff_last_blocks_eq_dotProduct`;
* `encDotProduct` (Eq. `eq:LWEdot`, `main.tex:230-233`), its exact phase/noise formula, and the
  sharp `dIn * B_E * B_W` integer noise growth bound;
* `packRotate` and `encVecMatMul` (Eq. `eq:pack_rotate`, `main.tex:241-244`), exact correctness
  when `dOut ≤ N`, multi-block output packing `encVecMatMulMultiBlock` for arbitrary `dOut`, and a
  concrete negacyclic wrap-around collision counterexample when `dOut > N` without output blocking;
* Batched matrix-multiplication KeySwitching (Eq. `eq:gpu_keyswitch`, `main.tex:287-300`), proved
  row-for-row identical to scalar `keySwitch`.
-/

public section

namespace Papers.arxiv_2505_07329

open scoped Matrix

/-! ### Block Partitioning and Reverse-Order Polynomial Encoding (`main.tex:227, 235`) -/

/-- Number of polynomial blocks `L = ⌈d / N⌉` needed to cover a vector of dimension `d` with
polynomial size `N` (`main.tex:227`). -/
def numBlocks (d N : ℕ) : ℕ :=
  (d + N - 1) / N

/-- For `0 < N`, `numBlocks d N` blocks of length `N` cover all `d` coordinates. -/
theorem le_numBlocks_mul {d N : ℕ} (hN : 0 < N) :
    d ≤ numBlocks d N * N := by
  rw [numBlocks]
  have hmod := Nat.div_add_mod (d + N - 1) N
  have hlt : (d + N - 1) % N < N := Nat.mod_lt _ hN
  rw [mul_comm]
  omega

/-- For `0 < d ≤ N`, a single block suffices (`numBlocks d N = 1`). -/
theorem numBlocks_eq_one_of_le {d N : ℕ} (hd : 0 < d) (hle : d ≤ N) :
    numBlocks d N = 1 := by
  rw [numBlocks]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- The `i`-th zero-padded input polynomial block `x̂_i` (`main.tex:227`), with coefficient
`x[i · N + k]` when `i · N + k < dIn` and `0` otherwise. -/
def encodeInputBlock {R : Type*} [Zero R] (dIn N : ℕ) (x : Fin dIn → R) (i : ℕ) :
    Cslib.Negacyclic R N :=
  Cslib.Negacyclic.ofCoeffs fun k =>
    if h : i * N + k.val < dIn then x ⟨i * N + k.val, h⟩ else 0

/-- The `i`-th zero-padded reverse-ordered weight polynomial block `ŵ_{i,j}` (`main.tex:235`),
with coefficient `ŵ_{i,j}[k] = w_j[i · N + N - 1 - k]` when in range and `0` otherwise. -/
def encodeWeightBlockRev {R : Type*} [Zero R] (dIn N : ℕ) (w : Fin dIn → R) (i : ℕ) :
    Cslib.Negacyclic R N :=
  Cslib.Negacyclic.ofCoeffs fun k =>
    if h : i * N + (N - 1 - k.val) < dIn then w ⟨i * N + (N - 1 - k.val), h⟩ else 0

@[simp] theorem coeffs_encodeInputBlock {R : Type*} [Zero R] (dIn N : ℕ) (x : Fin dIn → R)
    (i : ℕ) (k : Fin N) :
    (encodeInputBlock dIn N x i).coeffs k =
      if h : i * N + k.val < dIn then x ⟨i * N + k.val, h⟩ else 0 := by
  rfl

@[simp] theorem coeffs_encodeWeightBlockRev {R : Type*} [Zero R] (dIn N : ℕ) (w : Fin dIn → R)
    (i : ℕ) (k : Fin N) :
    (encodeWeightBlockRev dIn N w i).coeffs k =
      if h : i * N + (N - 1 - k.val) < dIn then w ⟨i * N + (N - 1 - k.val), h⟩ else 0 := by
  rfl

/-- In `R[X]/(X^N + 1)`, the highest coefficient `(N - 1)` of a product `a * b` has no negacyclic
wrap-around terms and equals `∑_k a_k · b_{N - 1 - k}` (`main.tex:235`). -/
theorem coeff_last_mul_eq_sum {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N)
    (a b : Cslib.Negacyclic R N) :
    (a * b).coeffs ⟨N - 1, by omega⟩ =
      ∑ k : Fin N, a.coeffs k * b.coeffs ⟨N - 1 - k.val, by omega⟩ := by
  rw [mul_comm, Cslib.Negacyclic.coeffs_mul, Cslib.negacyclicMul, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hle : k.val ≤ N - 1 := by omega
  simp only [Cslib.rotMatrix, Matrix.of_apply, hle, ↓reduceDIte, mul_comm]

/-- For a single block `i`, the `(N - 1)`-th coefficient of
`encodeInputBlock * encodeWeightBlockRev` is the exact partial dot product over coordinates
`[i · N, (i + 1) · N)` (`main.tex:235`). -/
theorem coeff_last_encodeInputBlock_mul_encodeWeightBlockRev {R : Type*} [CommRing R]
    {dIn N : ℕ} (hN : 0 < N) (x w : Fin dIn → R) (i : ℕ) :
    (encodeInputBlock dIn N x i * encodeWeightBlockRev dIn N w i).coeffs ⟨N - 1, by omega⟩ =
      ∑ k : Fin N,
        if h : i * N + k.val < dIn then x ⟨i * N + k.val, h⟩ * w ⟨i * N + k.val, h⟩ else 0 := by
  rw [coeff_last_mul_eq_sum hN]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrev : N - 1 - (N - 1 - k.val) = k.val := by omega
  simp only [coeffs_encodeInputBlock, coeffs_encodeWeightBlockRev, hrev]
  split_ifs with h
  · rfl
  · simp

/-- Summing the `(N - 1)`-th product coefficients over all `L = ⌈dIn / N⌉` blocks recovers the
exact full inner product `x ⬝ᵥ w` (`main.tex:227-235`). -/
theorem sum_coeff_last_blocks_eq_dotProduct {R : Type*} [CommRing R] {dIn N : ℕ} (hN : 0 < N)
    (x w : Fin dIn → R) :
    (∑ i : Fin (numBlocks dIn N),
        (encodeInputBlock dIn N x i.val * encodeWeightBlockRev dIn N w i.val).coeffs
          ⟨N - 1, by omega⟩) =
      x ⬝ᵥ w := by
  simp_rw [coeff_last_encodeInputBlock_mul_encodeWeightBlockRev hN]
  rw [← Finset.sum_product', Finset.univ_product_univ, dotProduct]
  have hcov : dIn ≤ numBlocks dIn N * N := le_numBlocks_mul hN
  let validSet : Finset (Fin (numBlocks dIn N) × Fin N) :=
    Finset.univ.filter (fun p => p.1.val * N + p.2.val < dIn)
  have hfilter :
      (∑ p : Fin (numBlocks dIn N) × Fin N,
          if h : p.1.val * N + p.2.val < dIn then
            x ⟨p.1.val * N + p.2.val, h⟩ * w ⟨p.1.val * N + p.2.val, h⟩
          else 0) =
        ∑ p ∈ validSet,
          if h : p.1.val * N + p.2.val < dIn then
            x ⟨p.1.val * N + p.2.val, h⟩ * w ⟨p.1.val * N + p.2.val, h⟩
          else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> rfl
  rw [hfilter]
  refine Finset.sum_bij
    (fun p hp => ⟨p.1.val * N + p.2.val, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · intro p₁ _ p₂ _ heq
    have hval : p₁.1.val * N + p₁.2.val = p₂.1.val * N + p₂.2.val := by
      simpa using congrArg Fin.val heq
    have hdiv : p₁.1.val = p₂.1.val := by
      have ha : (p₁.1.val * N + p₁.2.val) / N = p₁.1.val := by
        rw [mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt p₁.2.isLt, add_zero]
      have hb : (p₂.1.val * N + p₂.2.val) / N = p₂.1.val := by
        rw [mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt p₂.2.isLt, add_zero]
      rw [← ha, ← hb, hval]
    have hmod : p₁.2.val = p₂.2.val := by
      rw [hdiv] at hval
      omega
    exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
  · intro t _
    have hq : t.val / N < numBlocks dIn N := by
      have hlt : t.val < numBlocks dIn N * N := lt_of_lt_of_le t.isLt hcov
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    refine ⟨(⟨t.val / N, hq⟩, ⟨t.val % N, Nat.mod_lt _ hN⟩), ?_, ?_⟩
    · simp only [validSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdm := Nat.div_add_mod t.val N
      rw [mul_comm]
      omega
    · ext
      have hdm := Nat.div_add_mod t.val N
      dsimp
      rw [mul_comm]
      omega
  · intro p hp
    have hlt : p.1.val * N + p.2.val < dIn := (Finset.mem_filter.mp hp).2
    simp [hlt]

/-! ### Homomorphic Dot Product (Eq. `eq:LWEdot`, `main.tex:230-233`) -/

/-- Server-side encrypted dot product `LWE(x · w)` (Eq. `eq:LWEdot`, `main.tex:230-233`):
for encrypted input blocks `encBlocks` and cleartext weight vector `w`, multiplies each block by
the reversed weight block, applies `sampleExtract` at index `N - 1`, and sums the resulting LWE
ciphertexts. -/
def encDotProduct {q dIn N : ℕ} (hN : 0 < N)
    (encBlocks : Fin (numBlocks dIn N) → RLWECiphertext q N)
    (w : Fin dIn → ZMod q) : LWECiphertext q N :=
  ∑ i : Fin (numBlocks dIn N),
    sampleExtract ((encBlocks i).cleartextMul (encodeWeightBlockRev dIn N w i.val))
      ⟨N - 1, by omega⟩

/-- Exact phase and noise equation for `encDotProduct` (Eq. `eq:LWEdot`, `main.tex:230-233`):
given RLWE encryptions of the input blocks with noise polynomials `E i`, the resulting LWE phase
under `S.coeffs` equals `Δ · (x ⬝ᵥ w)` plus the accumulated `(N - 1)`-th noise coefficients. -/
theorem encDotProduct_phase {q dIn N : ℕ} (hN : 0 < N)
    (S : Cslib.Negacyclic (ZMod q) N) (Δ : ZMod q)
    (x w : Fin dIn → ZMod q)
    (encBlocks : Fin (numBlocks dIn N) → RLWECiphertext q N)
    (E : Fin (numBlocks dIn N) → Cslib.Negacyclic (ZMod q) N)
    (hphase : ∀ i, (encBlocks i).phase S = E i + Δ • encodeInputBlock dIn N x i.val) :
    (encDotProduct hN encBlocks w).phase S.coeffs =
      (∑ i : Fin (numBlocks dIn N),
          (E i * encodeWeightBlockRev dIn N w i.val).coeffs ⟨N - 1, by omega⟩) +
        Δ * (x ⬝ᵥ w) := by
  rw [encDotProduct, LWECiphertext.phase_sum]
  simp_rw [sampleExtract_phase, RLWECiphertext.phase_cleartextMul, hphase, add_mul,
    smul_mul_assoc, Cslib.Negacyclic.coeffs_add, Pi.add_apply, Cslib.Negacyclic.coeffs_smul,
    Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_coeff_last_blocks_eq_dotProduct hN]

/-- Sharp integer noise growth bound for `encDotProduct` (`main.tex:230-235, 448`):
if input block noise coefficients satisfy `|E_i[k]| ≤ B_E` and integer weights satisfy
`|w[t]| ≤ B_W`, then the total accumulated dot-product noise is bounded by `dIn · B_E · B_W`
(scaling linearly with `dIn`, unaffected by zero-padding beyond `dIn`). -/
theorem encDotProduct_noise_bound {dIn N : ℕ} (hN : 0 < N)
    (E : Fin (numBlocks dIn N) → Cslib.Negacyclic ℤ N) (w : Fin dIn → ℤ)
    {Be Bw : ℤ} (hBe : 0 ≤ Be)
    (hE : ∀ i k, |(E i).coeffs k| ≤ Be) (hw : ∀ t, |w t| ≤ Bw) :
    |∑ i : Fin (numBlocks dIn N),
        (E i * encodeWeightBlockRev dIn N w i.val).coeffs ⟨N - 1, by omega⟩| ≤
      (dIn : ℤ) * Be * Bw := by
  have hterm (i : Fin (numBlocks dIn N)) :
      (E i * encodeWeightBlockRev dIn N w i.val).coeffs ⟨N - 1, by omega⟩ =
        ∑ k : Fin N,
          if h : i.val * N + k.val < dIn then
            (E i).coeffs k * w ⟨i.val * N + k.val, h⟩
          else 0 := by
    rw [coeff_last_mul_eq_sum hN]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hrev : N - 1 - (N - 1 - k.val) = k.val := by omega
    simp only [coeffs_encodeWeightBlockRev, hrev]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  let validSet : Finset (Fin (numBlocks dIn N) × Fin N) :=
    Finset.univ.filter (fun p => p.1.val * N + p.2.val < dIn)
  have hfilter :
      (∑ p : Fin (numBlocks dIn N) × Fin N,
          if h : p.1.val * N + p.2.val < dIn then
            (E p.1).coeffs p.2 * w ⟨p.1.val * N + p.2.val, h⟩
          else 0) =
        ∑ p ∈ validSet,
          if h : p.1.val * N + p.2.val < dIn then
            (E p.1).coeffs p.2 * w ⟨p.1.val * N + p.2.val, h⟩
          else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> rfl
  rw [hfilter]
  have hcard : validSet.card = dIn := by
    have hbij : validSet.card = (Finset.univ : Finset (Fin dIn)).card := by
      refine Finset.card_bij
        (fun p hp => ⟨p.1.val * N + p.2.val, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p₁ _ p₂ _ heq
        have hval : p₁.1.val * N + p₁.2.val = p₂.1.val * N + p₂.2.val := by
          simpa using congrArg Fin.val heq
        have ha : (p₁.1.val * N + p₁.2.val) / N = p₁.1.val := by
          rw [mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt p₁.2.isLt, add_zero]
        have hb : (p₂.1.val * N + p₂.2.val) / N = p₂.1.val := by
          rw [mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt p₂.2.isLt, add_zero]
        have hdiv : p₁.1.val = p₂.1.val := by rw [← ha, ← hb, hval]
        have hmod : p₁.2.val = p₂.2.val := by
          rw [hdiv] at hval
          omega
        exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
      · intro t _
        have hcov : dIn ≤ numBlocks dIn N * N := le_numBlocks_mul hN
        have hq : t.val / N < numBlocks dIn N :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le t.isLt hcov)
        refine ⟨(⟨t.val / N, hq⟩, ⟨t.val % N, Nat.mod_lt _ hN⟩), ?_, ?_⟩
        · simp only [validSet, Finset.mem_filter, Finset.mem_univ, true_and]
          have hdm := Nat.div_add_mod t.val N
          rw [mul_comm]
          omega
        · ext
          have hdm := Nat.div_add_mod t.val N
          dsimp
          rw [mul_comm]
          omega
    simpa using hbij
  calc
    |∑ p ∈ validSet,
        if h : p.1.val * N + p.2.val < dIn then
          (E p.1).coeffs p.2 * w ⟨p.1.val * N + p.2.val, h⟩
        else 0|
      ≤ ∑ p ∈ validSet,
          |if h : p.1.val * N + p.2.val < dIn then
            (E p.1).coeffs p.2 * w ⟨p.1.val * N + p.2.val, h⟩
          else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ validSet, Be * Bw := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hlt : p.1.val * N + p.2.val < dIn := (Finset.mem_filter.mp hp).2
        simp only [hlt, ↓reduceDIte, abs_mul]
        exact mul_le_mul (hE p.1 p.2) (hw _) (abs_nonneg _) hBe
    _ = (validSet.card : ℤ) * (Be * Bw) := by simp
    _ = (dIn : ℤ) * Be * Bw := by rw [hcard, mul_assoc]

/-! ### Packing via KeySwitching + Rotation + ModulusSwitch (`main.tex:240-244`) -/

/-- Packing `dOut` LWE ciphertexts into an RLWE ciphertext via `KeySwitching` and negacyclic
`Rotate`, before the final `ModulusSwitch` (inner sum of Eq. `eq:pack_rotate`, `main.tex:242`). -/
def packRotate {q dOut N l : ℕ} (decomp : ZMod q → Fin l → ℤ)
    (ksk : KeySwitchKey q N N l)
    (lweCols : Fin dOut → LWECiphertext q N) : RLWECiphertext q N :=
  ∑ j : Fin dOut, (keySwitch decomp (lweCols j) ksk).rotate j.val

/-- Full encrypted vector -- clear matrix multiplication `RLWE(Wx)`
(Eq. `eq:pack_rotate`, `main.tex:241-244`). Here row `j` of `W` is the `j`-th output linear
functional (matching `(W *ᵥ x) j`). -/
def encVecMatMul {q qOut dIn dOut N l : ℕ} (hN : 0 < N)
    (decomp : ZMod q → Fin l → ℤ) (ksk : KeySwitchKey q N N l)
    (W : Matrix (Fin dOut) (Fin dIn) (ZMod q))
    (encBlocks : Fin (numBlocks dIn N) → RLWECiphertext q N) : RLWECiphertext qOut N :=
  (packRotate decomp ksk (fun j => encDotProduct hN encBlocks (W j))).modulusSwitch qOut

/-- Exact phase formula for `packRotate` when `dOut ≤ N` (`main.tex:240-244`):
each LWE ciphertext `lweCols j` with phase `e j + Δ * m j` lands cleanly in slot `j` of the packed
RLWE polynomial without wrap-around collisions, with explicit rotated LWE and key-switching
noise. -/
theorem packRotate_phase {q dOut N l : ℕ} (hdOut : dOut ≤ N)
    (decomp : ZMod q → Fin l → ℤ) (g : Fin l → ZMod q)
    (hdecomp : ∀ u : ZMod q, ∑ t : Fin l, (decomp u t : ZMod q) * g t = u)
    (s : Fin N → ZMod q) (S' : Cslib.Negacyclic (ZMod q) N)
    (ksk : KeySwitchKey q N N l)
    (noiseKSK : Fin N → Fin l → Cslib.Negacyclic (ZMod q) N)
    (hksk : ∀ i t, (ksk.entry i t).phase S' =
      noiseKSK i t + algebraMap (ZMod q) (Cslib.Negacyclic (ZMod q) N) (g t * s i))
    (lweCols : Fin dOut → LWECiphertext q N) (Δ : ZMod q)
    (e m : Fin dOut → ZMod q)
    (hlwe : ∀ j, (lweCols j).phase s = e j + Δ * m j) :
    (packRotate decomp ksk lweCols).phase S' =
      Δ • Cslib.Negacyclic.ofCoeffs (fun k => if hk : k.val < dOut then m ⟨k.val, hk⟩ else 0) +
        (Cslib.Negacyclic.ofCoeffs (fun k => if hk : k.val < dOut then e ⟨k.val, hk⟩ else 0) -
          ∑ j : Fin dOut,
            (∑ i : Fin N, ∑ t : Fin l,
              (decomp ((lweCols j).mask i) t : ZMod q) • noiseKSK i t) *
              (negacyclicX (ZMod q) N) ^ j.val) := by
  rw [packRotate, RLWECiphertext.phase_sum]
  simp_rw [RLWECiphertext.phase_rotate, keySwitch_phase decomp g hdecomp s S' _ ksk noiseKSK hksk,
    hlwe, map_add, map_mul, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hpack : ∀ f : Fin dOut → ZMod q,
      (∑ j : Fin dOut,
          algebraMap (ZMod q) (Cslib.Negacyclic (ZMod q) N) (f j) *
            (negacyclicX (ZMod q) N) ^ j.val) =
        Cslib.Negacyclic.ofCoeffs
          (fun k => if hk : k.val < dOut then f ⟨k.val, hk⟩ else 0) := by
    intro f
    ext k
    rw [Cslib.Negacyclic.coeffs_sum, Finset.sum_apply, Cslib.Negacyclic.coeffs_ofCoeffs]
    by_cases hk : k.val < dOut
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k.val, hk⟩]
      · rw [coeffs_algebraMap_mul_negacyclicX_pow (lt_of_lt_of_le hk hdOut)]
        simp
      · intro j _ hj
        rw [coeffs_algebraMap_mul_negacyclicX_pow (lt_of_lt_of_le j.isLt hdOut)]
        have hne : k.val ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [hne]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · simp only [hk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeffs_algebraMap_mul_negacyclicX_pow (lt_of_lt_of_le j.isLt hdOut)]
      have hne : k.val ≠ j.val := by omega
      simp [hne]
  have hmsg :
      (∑ j : Fin dOut,
          algebraMap (ZMod q) (Cslib.Negacyclic (ZMod q) N) Δ *
            algebraMap (ZMod q) (Cslib.Negacyclic (ZMod q) N) (m j) *
            (negacyclicX (ZMod q) N) ^ j.val) =
        Δ • Cslib.Negacyclic.ofCoeffs
          (fun k => if hk : k.val < dOut then m ⟨k.val, hk⟩ else 0) := by
    rw [← hpack m, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_assoc]
  rw [hpack e, hmsg]
  abel

/-- End-to-end pre-modulus-switch correctness of `encVecMatMul` for `dOut ≤ N`
(combining Eqs. `eq:LWEdot` and `eq:pack_rotate`, `main.tex:230-244`):
the packed RLWE ciphertext encrypts `W *ᵥ x` in its first `dOut` coefficients and `0` in the
remaining slots under `S'`, with explicit dot-product and key-switching noise. -/
theorem encVecMatMul_preModSwitch_phase {q dIn dOut N l : ℕ} (hN : 0 < N) (hdOut : dOut ≤ N)
    (decomp : ZMod q → Fin l → ℤ) (g : Fin l → ZMod q)
    (hdecomp : ∀ u : ZMod q, ∑ t : Fin l, (decomp u t : ZMod q) * g t = u)
    (S S' : Cslib.Negacyclic (ZMod q) N) (Δ : ZMod q)
    (ksk : KeySwitchKey q N N l)
    (noiseKSK : Fin N → Fin l → Cslib.Negacyclic (ZMod q) N)
    (hksk : ∀ i t, (ksk.entry i t).phase S' =
      noiseKSK i t + algebraMap (ZMod q) (Cslib.Negacyclic (ZMod q) N) (g t * S.coeffs i))
    (W : Matrix (Fin dOut) (Fin dIn) (ZMod q)) (x : Fin dIn → ZMod q)
    (encBlocks : Fin (numBlocks dIn N) → RLWECiphertext q N)
    (E : Fin (numBlocks dIn N) → Cslib.Negacyclic (ZMod q) N)
    (hphase : ∀ i, (encBlocks i).phase S = E i + Δ • encodeInputBlock dIn N x i.val) :
    (packRotate decomp ksk (fun j => encDotProduct hN encBlocks (W j))).phase S' =
      Δ • Cslib.Negacyclic.ofCoeffs
            (fun k => if hk : k.val < dOut then (W *ᵥ x) ⟨k.val, hk⟩ else 0) +
        (Cslib.Negacyclic.ofCoeffs (fun k =>
            if hk : k.val < dOut then
              ∑ i : Fin (numBlocks dIn N),
                (E i * encodeWeightBlockRev dIn N (W ⟨k.val, hk⟩) i.val).coeffs ⟨N - 1, by omega⟩
            else 0) -
          ∑ j : Fin dOut,
            (∑ i : Fin N, ∑ t : Fin l,
                (decomp ((encDotProduct hN encBlocks (W j)).mask i) t : ZMod q) •
                  noiseKSK i t) *
              (negacyclicX (ZMod q) N) ^ j.val) := by
  have hlwe : ∀ j : Fin dOut,
      (encDotProduct hN encBlocks (W j)).phase S.coeffs =
        (∑ i : Fin (numBlocks dIn N),
            (E i * encodeWeightBlockRev dIn N (W j) i.val).coeffs ⟨N - 1, by omega⟩) +
          Δ * (W *ᵥ x) j := by
    intro j
    rw [encDotProduct_phase hN S Δ x (W j) encBlocks E hphase, Matrix.mulVec, dotProduct_comm]
  exact packRotate_phase hdOut decomp g hdecomp S.coeffs S' ksk noiseKSK hksk
    (fun j => encDotProduct hN encBlocks (W j)) Δ _ (W *ᵥ x) hlwe

/-- Multi-block output packing for arbitrary `dOut` (including `dOut > N`, `main.tex:510` where
`L' = ⌈dOut / N⌉` output RLWE blocks are emitted): block `b` packs output rows
`b · N, …, min(dOut, (b + 1) · N) - 1`. -/
def packRotateBlock {q dOut N l : ℕ} (decomp : ZMod q → Fin l → ℤ)
    (ksk : KeySwitchKey q N N l) (lweCols : Fin dOut → LWECiphertext q N)
    (b : Fin (numBlocks dOut N)) : RLWECiphertext q N :=
  packRotate decomp ksk (fun j : Fin N =>
    if hj : b.val * N + j.val < dOut then lweCols ⟨b.val * N + j.val, hj⟩ else 0)

/-- Exact phase of output block `b` under multi-block packing `packRotateBlock`, working for all
`dOut` without wrap-around collisions (`main.tex:241-244, 510`). -/
theorem packRotateBlock_phase {q dOut N l : ℕ}
    (decomp : ZMod q → Fin l → ℤ) (g : Fin l → ZMod q)
    (hdecomp : ∀ u : ZMod q, ∑ t : Fin l, (decomp u t : ZMod q) * g t = u)
    (s : Fin N → ZMod q) (S' : Cslib.Negacyclic (ZMod q) N)
    (ksk : KeySwitchKey q N N l)
    (noiseKSK : Fin N → Fin l → Cslib.Negacyclic (ZMod q) N)
    (hksk : ∀ i t, (ksk.entry i t).phase S' =
      noiseKSK i t + algebraMap (ZMod q) (Cslib.Negacyclic (ZMod q) N) (g t * s i))
    (lweCols : Fin dOut → LWECiphertext q N) (Δ : ZMod q)
    (e m : Fin dOut → ZMod q)
    (hlwe : ∀ j, (lweCols j).phase s = e j + Δ * m j)
    (b : Fin (numBlocks dOut N)) :
    (packRotateBlock decomp ksk lweCols b).phase S' =
      Δ • encodeInputBlock dOut N m b.val +
        (encodeInputBlock dOut N e b.val -
          ∑ j : Fin N,
            (∑ i : Fin N, ∑ t : Fin l,
                (decomp ((if hj : b.val * N + j.val < dOut then
                  lweCols ⟨b.val * N + j.val, hj⟩ else 0).mask i) t : ZMod q) •
                  noiseKSK i t) *
              (negacyclicX (ZMod q) N) ^ j.val) := by
  have hlwe' : ∀ j : Fin N,
      (if hj : b.val * N + j.val < dOut then lweCols ⟨b.val * N + j.val, hj⟩ else 0).phase s =
        (if hj : b.val * N + j.val < dOut then e ⟨b.val * N + j.val, hj⟩ else 0) +
          Δ * (if hj : b.val * N + j.val < dOut then m ⟨b.val * N + j.val, hj⟩ else 0) := by
    intro j
    split_ifs with hj
    · exact hlwe ⟨b.val * N + j.val, hj⟩
    · simp
  have h := packRotate_phase (le_refl N) decomp g hdecomp s S' ksk noiseKSK hksk
    (fun j : Fin N =>
      if hj : b.val * N + j.val < dOut then lweCols ⟨b.val * N + j.val, hj⟩ else 0)
    Δ _ _ hlwe'
  simpa [packRotateBlock, encodeInputBlock] using h

/-- Formalization note witness (`main.tex:241-244`, Eq. `eq:pack_rotate`):
if `dOut > N` and Eq. `eq:pack_rotate` is applied literally into a single RLWE ciphertext without
output blocking (`packRotateBlock`), then term `j = N` wraps around negacyclically via
`X^N = -1` and subtracts from slot `0`. Concretely, for `N = 2, dOut = 3`, packing noiseless
trivial encryptions of `[1, 0, 1]` modulo `q = 16` gives slot `0` equal to `0 ≠ 1`. -/
theorem packRotate_wraparound_collision_counterexample :
    let decomp : ZMod 16 → Fin 1 → ℤ := fun u _ => u.val
    let ksk : KeySwitchKey 16 2 2 1 := ⟨fun _ _ => 0⟩
    let lweCols : Fin 3 → LWECiphertext 16 2 :=
      fun j => if j.val = 0 ∨ j.val = 2 then ⟨0, 1⟩ else ⟨0, 0⟩
    ((packRotate decomp ksk lweCols).phase 0).coeffs ⟨0, by omega⟩ = 0 ∧
      (1 : ZMod 16) ≠ 0 := by
  constructor
  · have hrot2 : (negacyclicX (ZMod 16) 2) ^ 2 = -1 := negacyclicX_pow_self (by omega)
    have hks : ∀ ct : LWECiphertext 16 2,
        (keySwitch (fun u (_ : Fin 1) => (u.val : ℤ)) ct ⟨fun _ _ => 0⟩).phase 0 =
          algebraMap (ZMod 16) (Cslib.Negacyclic (ZMod 16) 2) ct.body := by
      intro ct
      have h := keySwitch_phase (q := 16) (n := 2) (N := 2) (l := 1)
        (fun u _ => (u.val : ℤ)) (fun _ => 1)
        (fun u => by simp) 0 0 ct ⟨fun _ _ => 0⟩ (fun _ _ => 0)
        (fun _ _ => by simp)
      simpa [LWECiphertext.phase_zero_key] using h
    rw [packRotate, RLWECiphertext.phase_sum]
    simp_rw [RLWECiphertext.phase_rotate, hks]
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_one, hrot2, mul_neg_one,
      true_or, or_true, ↓reduceIte, show ¬(1 = 0 ∨ 1 = 2) by omega, map_zero, zero_mul, add_zero,
      add_neg_cancel, Cslib.Negacyclic.coeffs_zero, Pi.zero_apply]
  · decide

/-! ### GPU Batched Matrix-Form KeySwitching (`main.tex:286-300`, Eq. `eq:gpu_keyswitch`) -/

/-- Aggregated LWE mask matrix `A_LWE` of shape `dOut × N` (`main.tex:286`). -/
def lweMaskMatrix {q dOut N : ℕ} (lweCols : Fin dOut → LWECiphertext q N) :
    Matrix (Fin dOut) (Fin N) (ZMod q) :=
  Matrix.of fun j i => (lweCols j).mask i

/-- Aggregated LWE body vector `b_LWE` of length `dOut` (`main.tex:286`). -/
def lweBodyVec {q dOut N : ℕ} (lweCols : Fin dOut → LWECiphertext q N) :
    Fin dOut → ZMod q :=
  fun j => (lweCols j).body

/-- Decomposed LWE mask matrix `Decomp(A_LWE)` of shape `dOut × (N × l)` (`main.tex:294-301`). -/
def decompMatrix {q dOut N l : ℕ} (decomp : ZMod q → Fin l → ℤ)
    (lweCols : Fin dOut → LWECiphertext q N) :
    Matrix (Fin dOut) (Fin N × Fin l) (ZMod q) :=
  Matrix.of fun j p => (decomp ((lweCols j).mask p.1) p.2 : ZMod q)

/-- Key-switching key mask matrix `KSK_A` of shape `(N × l) × N` whose row `(i, t)` holds the
polynomial coefficients of `(ksk.entry i t).mask` (`main.tex:294, 301`). -/
def kskMaskMatrix {q N l : ℕ} (ksk : KeySwitchKey q N N l) :
    Matrix (Fin N × Fin l) (Fin N) (ZMod q) :=
  Matrix.of fun p k => (ksk.entry p.1 p.2).mask.coeffs k

/-- Key-switching key body matrix `KSK_B` of shape `(N × l) × N` whose row `(i, t)` holds the
polynomial coefficients of `(ksk.entry i t).body` (`main.tex:297, 301`). -/
def kskBodyMatrix {q N l : ℕ} (ksk : KeySwitchKey q N N l) :
    Matrix (Fin N × Fin l) (Fin N) (ZMod q) :=
  Matrix.of fun p k => (ksk.entry p.1 p.2).body.coeffs k

/-- Matrix-form GPU KeySwitching mask output `A_RLWE = 0 - MatMul(Decomp(A_LWE), KSK_A)`
(Eq. `eq:gpu_keyswitch`, `main.tex:294`). -/
def gpuKeySwitchMask {q dOut N l : ℕ} (decomp : ZMod q → Fin l → ℤ)
    (ksk : KeySwitchKey q N N l) (lweCols : Fin dOut → LWECiphertext q N) :
    Matrix (Fin dOut) (Fin N) (ZMod q) :=
  0 - decompMatrix decomp lweCols * kskMaskMatrix ksk

/-- Matrix-form GPU KeySwitching body output `B_RLWE = b_LWE - MatMul(Decomp(A_LWE), KSK_B)`
where `b_LWE` sits in the constant-term column `0` (Eq. `eq:gpu_keyswitch`, `main.tex:296-297`). -/
def gpuKeySwitchBody {q dOut N l : ℕ} (decomp : ZMod q → Fin l → ℤ)
    (ksk : KeySwitchKey q N N l) (lweCols : Fin dOut → LWECiphertext q N) :
    Matrix (Fin dOut) (Fin N) (ZMod q) :=
  Matrix.of (fun j k => if k.val = 0 then lweBodyVec lweCols j else 0) -
    decompMatrix decomp lweCols * kskBodyMatrix ksk

/-- Extracting the `j`-th output RLWE ciphertext from the batched GPU matrix outputs
`(A_RLWE, B_RLWE)` (`main.tex:288-301`). -/
def gpuKeySwitchRow {q dOut N l : ℕ} (decomp : ZMod q → Fin l → ℤ)
    (ksk : KeySwitchKey q N N l) (lweCols : Fin dOut → LWECiphertext q N)
    (j : Fin dOut) : RLWECiphertext q N :=
  ⟨Cslib.Negacyclic.ofCoeffs (gpuKeySwitchMask decomp ksk lweCols j),
   Cslib.Negacyclic.ofCoeffs (gpuKeySwitchBody decomp ksk lweCols j)⟩

/-- Exact equivalence between GPU batched matrix-form KeySwitching (Eq. `eq:gpu_keyswitch`,
`main.tex:287-300`) and column-wise `keySwitch` (`main.tex:136`): for every output index `j`, row
`j` of `(A_RLWE, B_RLWE)` equals `keySwitch decomp (lweCols j) ksk`. -/
theorem gpuKeySwitch_eq_keySwitch {q dOut N l : ℕ} (decomp : ZMod q → Fin l → ℤ)
    (ksk : KeySwitchKey q N N l) (lweCols : Fin dOut → LWECiphertext q N) (j : Fin dOut) :
    gpuKeySwitchRow decomp ksk lweCols j = keySwitch decomp (lweCols j) ksk := by
  ext k
  · simp only [gpuKeySwitchRow, gpuKeySwitchMask, keySwitch_mask,
      Cslib.Negacyclic.coeffs_ofCoeffs, Cslib.Negacyclic.coeffs_sub, Cslib.Negacyclic.coeffs_zero,
      Cslib.Negacyclic.coeffs_sum, Cslib.Negacyclic.coeffs_smul, Pi.sub_apply, Pi.zero_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.zero_apply, Matrix.mul_apply,
      decompMatrix, kskMaskMatrix, Matrix.of_apply, Finset.sum_apply, Fintype.sum_prod_type]
  · simp only [gpuKeySwitchRow, gpuKeySwitchBody, keySwitch_body, lweBodyVec,
      Cslib.Negacyclic.coeffs_ofCoeffs, Cslib.Negacyclic.coeffs_sub,
      Cslib.Negacyclic.coeffs_algebraMap, Cslib.Negacyclic.coeffs_sum,
      Cslib.Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.mul_apply, decompMatrix, kskBodyMatrix, Matrix.of_apply, Finset.sum_apply,
      Fintype.sum_prod_type]

end Papers.arxiv_2505_07329
