module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Bäumer, David Sutter, Stefan Woerner,
   "Approximate Quantum Fourier Transform in Logarithmic Depth on a Line", arXiv:2504.20832,
   https://arxiv.org/abs/2504.20832. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20832.ChannelLift
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Input Logarithmic-Depth 1D AQFT (`thm_QFT_1D`) and Remark 1

This module proves **Theorem 1.2 (`thm_QFT_1D`)** and **Remark 1 (`remark:randomstate`)** from
Elisa Bäumer, David Sutter, and Stefan Woerner, *"Approximate Quantum Fourier Transform in
Logarithmic Depth on a Line"* (`arXiv:2504.20832`).

## Main definitions

* `uniformizedState`: the coherent random-shift / random-phase state
  `|ψ'⟩_{ABE'} ∈ S_uni^{(1)}` (`main.tex:834–846`) with `E' = E × ZMod (2 ^ n) × ZMod (2 ^ n)`.
* `aqftGeneralCircuit`, `aqftGeneralUnitary`, `aqftGeneralChannel`: the explicit `4n`-qubit 1D
  nearest-neighbor dynamic circuit for classical random keys `(c₁, c₂) : ZMod (2 ^ n)²`
  implementing `ADD(+c₁) · QFS†(c₂) · QFT_uni^{(ε)} · ADD(+c₂) · QFS(c₁)` and its deferred-
  measurement randomized CPTP channel.

## Main results

* `uniformizedState_mem_uniformStateSetS`: every `ψ ∈ S` lifts to
  `uniformizedState n ψ ∈ S_uni^{(1)}`.
* `aqftGeneralCircuit_depth_le`: worst-case `4n`-qubit 1D depth `O(log(n / ε²))`.
* `aqftGeneral_mean_sq_err_le`, `theorem_aqft_general`: **Theorem 1.2 (`thm_QFT_1D`)** in both
  coherent mean-square / `eq:AQFT_def` form and deferred-measurement randomized `4n`-qubit dynamic
  circuit trace-distance form.
* `remark_randomstate_markov`: **Remark 1 (`remark:randomstate`, L874–876)** via Markov's
  inequality.
-/

public section

namespace Papers.arxiv_2504_20832

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Character Orthogonality and Uniformity Lifting (`main.tex:834–846`) -/

/-- Explicit complex-exponential evaluation of `ZMod.stdAddChar` on `ZMod (2 ^ n)`. -/
theorem stdAddChar_eq_exp_val (n : ℕ) (a : ZMod (2 ^ n)) :
    ZMod.stdAddChar a =
      Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (2 ^ n : ℕ)) := by
  have h1 := Cslib.Quantum.qft_apply_eq_exp (N := 2 ^ n) a 1
  rw [Cslib.Quantum.qft_apply, div_eq_inv_mul, ← Complex.ofReal_inv, mul_one] at h1
  have hne : ((((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ)) ≠ 0 := by positivity
  have hchar := mul_left_cancel₀ hne h1
  rw [hchar]
  by_cases hn0 : n = 0
  · subst hn0
    have ha : a = 0 := by
      apply ZMod.val_injective
      have hlt := ZMod.val_lt a
      simp only [pow_zero] at hlt
      rw [ZMod.val_zero]; omega
    subst ha; simp
  · have h2gt1 : 1 < 2 ^ n := Nat.one_lt_pow hn0 (by decide)
    have h1val : (1 : ZMod (2 ^ n)).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h2gt1]
    rw [h1val]; simp

/-- Character orthogonality on `ZMod (2 ^ n)`:
`∑ c, ω_N^{d * c} = if d = 0 then 2 ^ n else 0`. -/
theorem sum_stdAddChar_mul (n : ℕ) (d : ZMod (2 ^ n)) :
    ∑ c : ZMod (2 ^ n), ZMod.stdAddChar (d * c) = if d = 0 then (2 ^ n : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right hd]
    have hne1 : ZMod.stdAddChar d ≠ 1 := by
      intro heq
      rw [stdAddChar_eq_exp_val, Complex.exp_eq_one_iff] at heq
      obtain ⟨k, hk⟩ := heq
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2n : ((2 ^ n : ℕ) : ℂ) ≠ 0 := by positivity
      have hmul : (2 * Real.pi * Complex.I) * (d.val : ℂ) =
          (2 * Real.pi * Complex.I) * ((k : ℂ) * ((2 ^ n : ℕ) : ℂ)) := by
        have h1 := congrArg (fun z : ℂ => z * ((2 ^ n : ℕ) : ℂ)) hk
        simp only [div_mul_cancel₀ _ h2n] at h1
        linear_combination h1
      have hd_eq : (d.val : ℂ) = (k : ℂ) * ((2 ^ n : ℕ) : ℂ) := mul_left_cancel₀ h2pi hmul
      have hd_int : (d.val : ℤ) = k * (2 ^ n : ℤ) := by
        have hre := congrArg Complex.re hd_eq
        simp only [Complex.natCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
          Complex.natCast_im, mul_zero, sub_zero] at hre
        exact_mod_cast hre
      have hd_pos : 0 < d.val := Nat.pos_of_ne_zero fun h => hd (by
        apply ZMod.val_injective; rwa [ZMod.val_zero])
      have hd_lt : d.val < 2 ^ n := ZMod.val_lt d
      have hk_pos : 0 < k := by nlinarith
      have hk_lt : k < 1 := by nlinarith
      omega
    have hshift : ZMod.stdAddChar d * ∑ c : ZMod (2 ^ n), ZMod.stdAddChar (d * c) =
        ∑ c : ZMod (2 ^ n), ZMod.stdAddChar (d * c) := by
      rw [Finset.mul_sum]
      trans ∑ c : ZMod (2 ^ n), ZMod.stdAddChar (d * (c + 1))
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      · exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod (2 ^ n))) _ _ fun _ => rfl
    have hsub : (ZMod.stdAddChar d - 1) * ∑ c : ZMod (2 ^ n), ZMod.stdAddChar (d * c) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)

/-- The coherent uniformized state `|ψ'⟩_{ABE'}` (`main.tex:834–846`) with extended environment
`E' = E × ZMod (2 ^ n) × ZMod (2 ^ n)`, obtained by applying `ADD_{A, C_2} · QFS_{A, C_1}` to
`|ψ⟩_{ABE} ⊗ |c⟩_C`. -/
noncomputable def uniformizedState (n : ℕ) {E : Type*}
    (ψ : EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E)) :
    EuclideanSpace ℂ ((Fin (2 * n) → Bool) × (E × ZMod (2 ^ n) × ZMod (2 ^ n))) :=
  WithLp.toLp 2 fun p =>
    if (meshedEquiv n p.1).2 = (fun _ => false) then
      ((((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) *
        ampS n ψ (bitsEquivZMod n (meshedEquiv n p.1).1 - p.2.2.2) p.2.1 *
        ZMod.stdAddChar ((bitsEquivZMod n (meshedEquiv n p.1).1 - p.2.2.2) * p.2.2.1))
    else 0

theorem uniformizedState_apply (n : ℕ) {E : Type*}
    (ψ : EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E))
    (x : Fin (2 * n) → Bool) (m : E) (c₁ c₂ : ZMod (2 ^ n)) :
    (uniformizedState n ψ).ofLp (x, (m, c₁, c₂)) =
      if (meshedEquiv n x).2 = (fun _ => false) then
        ((((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) *
          ampS n ψ (bitsEquivZMod n (meshedEquiv n x).1 - c₂) m *
          ZMod.stdAddChar ((bitsEquivZMod n (meshedEquiv n x).1 - c₂) * c₁))
      else 0 := by
  rfl

private theorem norm_stdAddChar (n : ℕ) (a : ZMod (2 ^ n)) : ‖ZMod.stdAddChar a‖ = 1 := by
  rw [stdAddChar_eq_exp_val]
  have heq : 2 * Real.pi * Complex.I * (a.val : ℂ) / (2 ^ n : ℕ) =
      ((2 * Real.pi * (a.val : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private theorem sum_norm_sq_ampS (n : ℕ) {E : Type*} [Fintype E]
    {ψ : EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E)} (hψ : ψ ∈ stateSetS n E) :
    ∑ j : ZMod (2 ^ n), ∑ m : E, ‖ampS n ψ j m‖ ^ 2 = 1 := by
  rw [mem_stateSetS_iff] at hψ
  have h1 : ‖ψ‖ ^ 2 = 1 := by rw [hψ.1]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at h1
  rw [← h1]
  let e : (Fin (2 * n) → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) := meshedEquiv n
  rw [Fintype.sum_equiv e (fun x => ∑ m : E, ‖ψ.ofLp (x, m)‖ ^ 2)
    (fun ab => ∑ m : E, ‖ψ.ofLp (e.symm ab, m)‖ ^ 2)
    (fun x => by simp only [Equiv.symm_apply_apply])]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_equiv (bitsEquivZMod n).symm (fun j => ∑ m : E, ‖ampS n ψ j m‖ ^ 2)
    (fun a => ∑ m : E, ‖ampS n ψ (bitsEquivZMod n a) m‖ ^ 2) (fun j => by simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (fun _ : Fin n => false)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [ampS_eq_ofLp, Equiv.symm_apply_apply]
  · intro b _ hb
    refine Finset.sum_eq_zero fun m _ => ?_
    have hzero : ψ.ofLp (e.symm (a, b), m) = 0 :=
      hψ.2 (e.symm (a, b)) m (by simp [e, hb])
    rw [hzero, norm_zero]; norm_num
  · simp

/-- **Uniformity lifting (`main.tex:834–846`)**: for every `ψ ∈ S`, the coherently randomized state
`uniformizedState n ψ` lies in `S_uni^{(1)}` over `E' = E × ZMod (2 ^ n) × ZMod (2 ^ n)`. -/
theorem uniformizedState_mem_uniformStateSetS (n : ℕ) {E : Type*} [Fintype E]
    {ψ : EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E)} (hψ : ψ ∈ stateSetS n E) :
    uniformizedState n ψ ∈ uniformStateSetS n (E × ZMod (2 ^ n) × ZMod (2 ^ n)) 1 := by
  have hamp := sum_norm_sq_ampS n hψ
  rw [mem_uniformStateSetS_iff, mem_stateSetS_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- Norm equals 1
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    let e := meshedEquiv n
    rw [Fintype.sum_equiv e (fun x => ∑ p, ‖(uniformizedState n ψ).ofLp (x, p)‖ ^ 2)
      (fun ab => ∑ p, ‖(uniformizedState n ψ).ofLp (e.symm ab, p)‖ ^ 2)
      (fun x => by simp only [Equiv.symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    have hb0 : ∀ a : Fin n → Bool,
        ∑ b : Fin n → Bool,
            ∑ p : E × ZMod (2 ^ n) × ZMod (2 ^ n),
              ‖(uniformizedState n ψ).ofLp (e.symm (a, b), p)‖ ^ 2 =
          ∑ m : E, ∑ c₁ : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n),
            ((2 ^ n : ℝ)⁻¹) ^ 2 * ‖ampS n ψ (bitsEquivZMod n a - c₂) m‖ ^ 2 := by
      intro a
      rw [Finset.sum_eq_single (fun _ : Fin n => false)]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
        rw [uniformizedState_apply]
        simp only [e, Equiv.apply_symm_apply, ↓reduceIte, norm_mul, norm_stdAddChar, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < (2 ^ n : ℝ)⁻¹ by
            positivity), mul_pow]
      · intro b _ hb
        refine Finset.sum_eq_zero fun ⟨m, c₁, c₂⟩ _ => ?_
        rw [uniformizedState_apply]
        simp [e, hb]
      · simp
    simp_rw [hb0]
    rw [Fintype.sum_equiv (bitsEquivZMod n) _
      (fun j => ∑ m : E, ∑ c₁ : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n),
        ((2 ^ n : ℝ)⁻¹) ^ 2 * ‖ampS n ψ (j - c₂) m‖ ^ 2)
      (fun _ => rfl)]
    have hrearr :
        ∑ j : ZMod (2 ^ n), ∑ m : E, ∑ c₁ : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n),
            ((2 ^ n : ℝ)⁻¹) ^ 2 * ‖ampS n ψ (j - c₂) m‖ ^ 2 =
          ((2 ^ n : ℝ)⁻¹) ^ 2 * (2 ^ n : ℝ) *
            ∑ c₂ : ZMod (2 ^ n), ∑ j : ZMod (2 ^ n), ∑ m : E, ‖ampS n ψ (j - c₂) m‖ ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      calc ∑ j : ZMod (2 ^ n), ∑ m : E, (2 ^ n : ℝ) *
              ∑ c₂ : ZMod (2 ^ n), ((2 ^ n : ℝ)⁻¹) ^ 2 * ‖ampS n ψ (j - c₂) m‖ ^ 2
          = ∑ j : ZMod (2 ^ n), ∑ m : E, ∑ c₂ : ZMod (2 ^ n),
              ((2 ^ n : ℝ)⁻¹) ^ 2 * (2 ^ n : ℝ) * ‖ampS n ψ (j - c₂) m‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun c₂ _ => by ring
        _ = ∑ j : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n), ∑ m : E,
              ((2 ^ n : ℝ)⁻¹) ^ 2 * (2 ^ n : ℝ) * ‖ampS n ψ (j - c₂) m‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ c₂ : ZMod (2 ^ n), ∑ j : ZMod (2 ^ n), ∑ m : E,
              ((2 ^ n : ℝ)⁻¹) ^ 2 * (2 ^ n : ℝ) * ‖ampS n ψ (j - c₂) m‖ ^ 2 :=
            Finset.sum_comm
        _ = ((2 ^ n : ℝ)⁻¹) ^ 2 * (2 ^ n : ℝ) *
              ∑ c₂ : ZMod (2 ^ n), ∑ j : ZMod (2 ^ n), ∑ m : E, ‖ampS n ψ (j - c₂) m‖ ^ 2 := by
            simp_rw [← Finset.mul_sum]
    rw [hrearr]
    have hshift : ∀ c₂ : ZMod (2 ^ n),
        ∑ j : ZMod (2 ^ n), ∑ m : E, ‖ampS n ψ (j - c₂) m‖ ^ 2 = 1 := fun c₂ => by
      rw [Fintype.sum_equiv (Equiv.subRight c₂)
        (fun j => ∑ m : E, ‖ampS n ψ (j - c₂) m‖ ^ 2)
        (fun k => ∑ m : E, ‖ampS n ψ k m‖ ^ 2) (fun _ => rfl), hamp]
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
    field_simp [h2n]
  · -- Register B is |0⟩
    intro x ⟨m, c₁, c₂⟩ hne
    rw [uniformizedState_apply, ite_eq_right hne]
  · -- Uniformity & orthogonality: `‖∑_{m,c₁,c₂} β_{j,m'} β_{l,m'}^*‖ ≤ δ_{j,l} / 2^n`
    intro j l
    have hsum :
        ∑ p : E × ZMod (2 ^ n) × ZMod (2 ^ n),
            ampS n (uniformizedState n ψ) j p * star (ampS n (uniformizedState n ψ) l p) =
          ((((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) ^ 2) *
            (∑ c₁ : ZMod (2 ^ n), ZMod.stdAddChar ((j - l) * c₁)) *
            (∑ c₂ : ZMod (2 ^ n), ∑ m : E, ampS n ψ (j - c₂) m * star (ampS n ψ (l - c₂) m)) := by
      have hterm : ∀ (m : E) (c₁ c₂ : ZMod (2 ^ n)),
          ampS n (uniformizedState n ψ) j (m, c₁, c₂) *
              star (ampS n (uniformizedState n ψ) l (m, c₁, c₂)) =
            ((((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) ^ 2) * ZMod.stdAddChar ((j - l) * c₁) *
              (ampS n ψ (j - c₂) m * star (ampS n ψ (l - c₂) m)) := fun m c₁ c₂ => by
        rw [ampS_eq_ofLp, ampS_eq_ofLp, uniformizedState_apply, uniformizedState_apply]
        simp only [Equiv.apply_symm_apply, ↓reduceIte, star_mul', Complex.star_def,
          Complex.conj_ofReal]
        rw [← AddChar.map_neg_eq_conj]
        calc
          (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) * ampS n ψ (j - c₂) m * ZMod.stdAddChar ((j - c₂) * c₁) *
              ((((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (ampS n ψ (l - c₂) m) *
                ZMod.stdAddChar (-((l - c₂) * c₁)))
            = ((((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) ^ 2) *
                (ZMod.stdAddChar ((j - c₂) * c₁) * ZMod.stdAddChar (-((l - c₂) * c₁))) *
                (ampS n ψ (j - c₂) m * starRingEnd ℂ (ampS n ψ (l - c₂) m)) := by ring
          _ = ((((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) ^ 2) * ZMod.stdAddChar ((j - l) * c₁) *
                (ampS n ψ (j - c₂) m * starRingEnd ℂ (ampS n ψ (l - c₂) m)) := by
              rw [← AddChar.map_add_eq_mul]; congr 3; ring
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hterm]
      calc ∑ m : E, ∑ c₁ : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n),
              ((((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) ^ 2) * ZMod.stdAddChar ((j - l) * c₁) *
                (ampS n ψ (j - c₂) m * star (ampS n ψ (l - c₂) m))
          = ∑ m : E, ∑ c₂ : ZMod (2 ^ n), ∑ c₁ : ZMod (2 ^ n),
              ((((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) ^ 2) * ZMod.stdAddChar ((j - l) * c₁) *
                (ampS n ψ (j - c₂) m * star (ampS n ψ (l - c₂) m)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ c₂ : ZMod (2 ^ n), ∑ m : E, ∑ c₁ : ZMod (2 ^ n),
              ((((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) ^ 2) * ZMod.stdAddChar ((j - l) * c₁) *
                (ampS n ψ (j - c₂) m * star (ampS n ψ (l - c₂) m)) :=
            Finset.sum_comm
        _ = ∑ c₂ : ZMod (2 ^ n), ∑ m : E,
              (((((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) ^ 2) *
                ∑ c₁ : ZMod (2 ^ n), ZMod.stdAddChar ((j - l) * c₁)) *
                (ampS n ψ (j - c₂) m * star (ampS n ψ (l - c₂) m)) := by
            refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = ((((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) ^ 2) *
              (∑ c₁ : ZMod (2 ^ n), ZMod.stdAddChar ((j - l) * c₁)) *
              (∑ c₂ : ZMod (2 ^ n), ∑ m : E, ampS n ψ (j - c₂) m * star (ampS n ψ (l - c₂) m)) := by
            simp_rw [← Finset.mul_sum]
    rw [hsum, sum_stdAddChar_mul]
    by_cases hjl : j = l
    · subst hjl
      simp only [sub_self, ↓reduceIte]
      have hinner :
          ∑ c₂ : ZMod (2 ^ n), ∑ m : E, ampS n ψ (j - c₂) m * star (ampS n ψ (j - c₂) m) = 1 := by
        have hnorm : ∀ c₂ m,
            ampS n ψ (j - c₂) m * star (ampS n ψ (j - c₂) m) =
              ((‖ampS n ψ (j - c₂) m‖ ^ 2 : ℝ) : ℂ) := fun c₂ m => by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [hnorm]
        have hsum1 : ∑ c₂ : ZMod (2 ^ n), ∑ m : E, ‖ampS n ψ (j - c₂) m‖ ^ 2 = 1 := by
          rw [Fintype.sum_equiv (Equiv.subLeft j)
            (fun c₂ => ∑ m : E, ‖ampS n ψ (j - c₂) m‖ ^ 2)
            (fun k => ∑ m : E, ‖ampS n ψ k m‖ ^ 2) (fun _ => rfl), hamp]
        have hcast : ∀ c₂ : ZMod (2 ^ n),
            ∑ m : E, ((‖ampS n ψ (j - c₂) m‖ ^ 2 : ℝ) : ℂ) =
              ((∑ m : E, ‖ampS n ψ (j - c₂) m‖ ^ 2 : ℝ) : ℂ) := fun _ => by push_cast; rfl
        simp_rw [hcast, ← Complex.ofReal_sum]
        rw [hsum1, Complex.ofReal_one]
      rw [hinner, mul_one]
      have hval : ((((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) ^ 2) * (2 ^ n : ℂ) =
          (((1 / (2 ^ n : ℝ)) : ℝ) : ℂ) := by
        have h2n : (2 ^ n : ℂ) ≠ 0 := by positivity
        push_cast; field_simp [h2n]
      rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    · have hne : j - l ≠ 0 := sub_ne_zero.mpr hjl
      simp [hne, hjl]

/-! ### Explicit `4n`-Qubit Dynamic Circuit and Theorem 1.2 (`thm_QFT_1D`) -/

/-- Explicit `4n`-qubit 1D nearest-neighbor dynamic circuit for **Theorem 1.2 (`thm_QFT_1D`)**
parameterized by classical random keys `(c₁, c₂) : ZMod (2 ^ n) × ZMod (2 ^ n)`:
`QFS(c₁) → ADD_MSB(+c₂) → QFT_uni^{(ε)} → QFS†(c₂) → ADD_LSB(+c₁)`. -/
noncomputable def aqftGeneralCircuit (n : ℕ) (ε : ℝ) (c₁ c₂ : ZMod (2 ^ n)) :
    DynamicLineCircuit (4 * n) :=
  DynamicLineCircuit.seqList
    [ DynamicLineCircuit.ofLineCircuit (classicalPhaseMSBOn4n n c₁),
      classicalAddMSBDynamicCircuit n c₂,
      DynamicLineCircuit.ofLineCircuit (aqftUniformCircuit n ε 1).lift2nTo4n,
      DynamicLineCircuit.ofLineCircuit (classicalPhaseLSBOn4n n (-c₂)),
      classicalAddDynamicCircuit n c₁ ]

/-- Coherent `4n`-qubit unitary corresponding to key `(c₁, c₂)` in `eq:constr_generalinputs2`:
`ADD_LSB(+c₁) · QFS†(c₂) · QFT_uni^{(ε)} · ADD_MSB(+c₂) · QFS(c₁)`. -/
noncomputable def aqftGeneralUnitary (n : ℕ) (ε : ℝ) (c₁ c₂ : ZMod (2 ^ n)) :
    unitaryGroup (Fin (4 * n) → Bool) ℂ :=
  addConstLSBOn4n n c₁ * (classicalPhaseLSBOn4n n (-c₂)).matrix *
    lift2nUnitary (aqftUniformCircuit n ε 1).matrix *
    addConstMSBOn4n n c₂ * (classicalPhaseMSBOn4n n c₁).matrix

/-- Randomized deferred-measurement `4n`-qubit CPTP channel for **Theorem 1.2 (`thm_QFT_1D`)**,
uniformly averaging `aqftGeneralCircuit n ε c₁ c₂` over `(c₁, c₂) ∈ ZMod (2 ^ n)²`. -/
noncomputable def aqftGeneralChannel (n : ℕ) (ε : ℝ) {E : Type*} [Fintype E] [DecidableEq E]
    (ρ : Matrix ((Fin (4 * n) → Bool) × E) ((Fin (4 * n) → Bool) × E) ℂ) :
    Matrix ((Fin (4 * n) → Bool) × E) ((Fin (4 * n) → Bool) × E) ℂ :=
  ((((2 ^ n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) •
    ∑ c₁ : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n), (aqftGeneralCircuit n ε c₁ c₂).applyChannelExt ρ

theorem aqftGeneralCircuit_depth_le {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (c₁ c₂ : ZMod (2 ^ n)) :
    ((aqftGeneralCircuit n ε c₁ c₂).depth : ℝ) ≤
      16917 * Real.log ((n : ℝ) / ε ^ 2) + 18380 := by
  have hnat : (aqftGeneralCircuit n ε c₁ c₂).depth ≤
      6064 * Nat.log 2 n + 9 * (aqftUniformCircuit n ε 1).depth + 56 := by
    unfold aqftGeneralCircuit
    simp only [DynamicLineCircuit.seqList_cons, DynamicLineCircuit.seqList_nil,
      DynamicLineCircuit.depth_seq, DynamicLineCircuit.depth_ofLineCircuit,
      classicalPhaseMSBOn4n_depth, classicalPhaseLSBOn4n_depth, LineCircuit.depth_nil]
    have h1 := classicalAddMSBDynamicCircuit_depth_le n c₂
    have h2 := LineCircuit.depth_lift2nTo4n_le (aqftUniformCircuit n ε 1)
    have h3 := classicalAddDynamicCircuit_depth_le n c₁
    omega
  have hr : ((aqftGeneralCircuit n ε c₁ c₂).depth : ℝ) ≤
      6064 * (Nat.log 2 n : ℝ) + 9 * ((aqftUniformCircuit n ε 1).depth : ℝ) + 56 := by
    exact_mod_cast hnat
  have huni := (lemma_aqft_uniform_one.{0} hn hε0 hε1).1
  have hpow_le : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hn_le_div : (n : ℝ) ≤ (n : ℝ) / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hε2 : ε ^ 2 < 1 := by nlinarith
    nlinarith
  have hlog_n_le : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) / ε ^ 2) :=
    Real.log_le_log (by exact_mod_cast hn) hn_le_div
  have hnat_log : (Nat.log 2 n : ℝ) ≤ (3 / 2 : ℝ) * Real.log ((n : ℝ) / ε ^ 2) := by
    have h1 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow_le
    have h2 : 0 ≤ Real.log ((n : ℝ) / ε ^ 2) := by
      apply Real.log_nonneg
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hε2 : ε ^ 2 < 1 := by nlinarith
      rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  linarith

/-- Restriction of an ancilla-zero `4n`-qubit bipartite pure state to its `2n`-qubit `(A, B)`
component on wires `(4k, 4k + 1)`. -/
noncomputable def restrict4nStateTo2n (n : ℕ) {E : Type*}
    (ψ : EuclideanSpace ℂ ((Fin (4 * n) → Bool) × E)) :
    EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E) :=
  WithLp.toLp 2 fun p => ψ.ofLp ((split4nEquiv n).symm (p.1, fun _ => false), p.2)

private theorem restrict4nStateTo2n_mem_stateSetS (n : ℕ) {E : Type*} [Fintype E]
    {ψ : EuclideanSpace ℂ ((Fin (4 * n) → Bool) × E)} (hnorm : ‖ψ‖ = 1)
    (hanc : ∀ x e, (∃ a ∈ classicalAddAncSet n, x a = true) → ψ.ofLp (x, e) = 0) :
    restrict4nStateTo2n n ψ ∈ stateSetS n E := by
  rw [mem_stateSetS_iff]
  refine ⟨?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, ← (show ‖ψ‖ ^ 2 = 1 by rw [hnorm]; norm_num), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Fintype.sum_equiv (split4nEquiv n) (fun x => ∑ e : E, ‖ψ.ofLp (x, e)‖ ^ 2)
      (fun zw => ∑ e : E, ‖ψ.ofLp ((split4nEquiv n).symm zw, e)‖ ^ 2)
      (fun x => by simp only [Equiv.symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single (fun _ : Fin (2 * n) => false)]
    · rfl
    · intro w _ hw
      have hex : ∃ q : Fin (2 * n), w q = true := by
        by_contra hall; push Not at hall
        exact hw (funext fun q => Bool.eq_false_iff.mpr (hall q))
      obtain ⟨q, hq⟩ := hex
      refine Finset.sum_eq_zero fun e _ => ?_
      have ha : (⟨4 * (q.val / 2) + q.val % 2 + 2, by omega⟩ : Fin (4 * n)) ∈
          classicalAddAncSet n := by
        rw [mem_classicalAddAncSet_iff]; dsimp only; omega
      have htrue : (split4nEquiv n).symm (z, w) ⟨4 * (q.val / 2) + q.val % 2 + 2, by omega⟩ =
          true := by
        have hstep := congrFun (congrArg Prod.snd ((split4nEquiv n).apply_symm_apply (z, w))) q
        exact hstep.trans hq
      rw [hanc _ e ⟨_, ha, htrue⟩, norm_zero]; norm_num
    · simp
  · intro z e hzb
    have hex : ∃ m : Fin n, z (bWire n m) = true := by
      by_contra hall; push Not at hall
      exact hzb (funext fun m => Bool.eq_false_iff.mpr (hall m))
    obtain ⟨m, hm⟩ := hex
    have ha : lift2nEmb n (bWire n m) ∈ classicalAddAncSet n := by
      rw [mem_classicalAddAncSet_iff]; simp only [lift2nEmb_val, bWire_val]; omega
    have htrue : (split4nEquiv n).symm (z, fun _ => false) (lift2nEmb n (bWire n m)) = true := by
      have hstep := congrFun (congrArg Prod.fst
        ((split4nEquiv n).apply_symm_apply (z, fun _ => false))) (bWire n m)
      exact hstep.trans hm
    exact hanc _ e ⟨_, ha, htrue⟩

/-- **Mean-square coherent accuracy (`eq:AQFT_def`, `main.tex:856–864`)**: for every `n ≥ 1`,
`0 < ε < 1`, finite environment `E`, and unit vector `ψ` supported on `|0⟩_{BXw}`, the average
squared error of `aqftGeneralUnitary n ε c₁ c₂` over `(c₁, c₂) ∈ ZMod (2 ^ n)²` is at most `ε²`. -/
theorem aqftGeneral_mean_sq_err_le {n : ℕ} {ε : ℝ} {E : Type*} [Fintype E] [DecidableEq E]
    (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    {ψ : EuclideanSpace ℂ ((Fin (4 * n) → Bool) × E)} (hnorm : ‖ψ‖ = 1)
    (hanc : ∀ x e, (∃ a ∈ classicalAddAncSet n, x a = true) → ψ.ofLp (x, e) = 0) :
    ((2 ^ n : ℝ) ^ 2)⁻¹ *
        ∑ c₁ : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n),
          ‖unitaryEquiv (onFirst (κ := E) (aqftGeneralUnitary n ε c₁ c₂)) ψ -
            unitaryEquiv (onFirst (κ := E) (qftOn4n n)) ψ‖ ^ 2 ≤ ε ^ 2 := by
  set U := (aqftUniformCircuit n ε 1).matrix
  have honMul : ∀ {W : ℕ} (A B : unitaryGroup (Fin W → Bool) ℂ),
      onFirst (κ := E) (A * B) = onFirst (κ := E) A * onFirst (κ := E) B := fun A B => by
    apply Subtype.ext; simp [Cslib.Quantum.coe_onFirst, ← Matrix.mul_kronecker_mul]
  let ψ₂ := restrict4nStateTo2n n ψ
  have hψ₂S : ψ₂ ∈ stateSetS n E := restrict4nStateTo2n_mem_stateSetS n hnorm hanc
  let ψ' := uniformizedState n ψ₂
  have hψ'S : ψ' ∈ uniformStateSetS n (E × ZMod (2 ^ n) × ZMod (2 ^ n)) 1 :=
    uniformizedState_mem_uniformStateSetS n hψ₂S
  -- Step 1: For each `(c₁, c₂)`, reduce the `4n`-qubit norm to the `(c₁, c₂)`-slice of `ψ'`
  have hslice : ∀ c₁ c₂ : ZMod (2 ^ n),
      ‖unitaryEquiv (onFirst (κ := E) (aqftGeneralUnitary n ε c₁ c₂)) ψ -
          unitaryEquiv (onFirst (κ := E) (qftOn4n n)) ψ‖ ^ 2 =
        (2 ^ n : ℝ) ^ 2 *
          ∑ z : Fin (2 * n) → Bool, ∑ m : E,
            ‖(unitaryEquiv (onFirst (κ := E × ZMod (2 ^ n) × ZMod (2 ^ n)) U) ψ' -
              unitaryEquiv (onFirst (κ := E × ZMod (2 ^ n) × ZMod (2 ^ n)) (qftAB n)) ψ').ofLp
                (z, (m, c₁, c₂))‖ ^ 2 := by
    intro c₁ c₂
    let dec : unitaryGroup (Fin (4 * n) → Bool) ℂ :=
      addConstLSBOn4n n c₁ * (classicalPhaseLSBOn4n n (-c₂)).matrix
    let enc : unitaryGroup (Fin (4 * n) → Bool) ℂ :=
      addConstMSBOn4n n c₂ * (classicalPhaseMSBOn4n n c₁).matrix
    have hqft_cancel :
        unitaryEquiv (onFirst (κ := E) (qftOn4n n)) ψ =
          unitaryEquiv (onFirst (κ := E) (dec * qftOn4n n * enc)) ψ := by
      ext ⟨y, e⟩
      rw [unitaryEquiv_apply, unitaryEquiv_apply, Cslib.Quantum.coe_onFirst,
        Cslib.Quantum.coe_onFirst, Matrix.kronecker_one_mulVec_apply,
        Matrix.kronecker_one_mulVec_apply, mulVec, mulVec, dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : ∀ a ∈ classicalAddAncSet n, x a = false
      · have h5 := exact_five_step_cancellation_on_ancZero n c₁ c₂ y x hx
        have hassoc : dec * qftOn4n n * enc =
            addConstLSBOn4n n c₁ * (classicalPhaseLSBOn4n n (-c₂)).matrix * qftOn4n n *
              addConstMSBOn4n n c₂ * (classicalPhaseMSBOn4n n c₁).matrix := by
          simp only [dec, enc, mul_assoc]
        rw [hassoc, h5]
      · push Not at hx
        obtain ⟨a, ha, hxa⟩ := hx
        rw [hanc x e ⟨a, ha, Bool.eq_true_of_not_eq_false hxa⟩, mul_zero, mul_zero]
    have hgen_eq : aqftGeneralUnitary n ε c₁ c₂ = dec * lift2nUnitary U * enc := by
      simp only [aqftGeneralUnitary, dec, enc, U, mul_assoc]
    rw [hqft_cancel, hgen_eq]
    have hfact :
        unitaryEquiv (onFirst (κ := E) (dec * lift2nUnitary U * enc)) ψ -
            unitaryEquiv (onFirst (κ := E) (dec * qftOn4n n * enc)) ψ =
          unitaryEquiv (onFirst (κ := E) dec)
            (unitaryEquiv (onFirst (κ := E) (lift2nUnitary U))
                (unitaryEquiv (onFirst (κ := E) enc) ψ) -
              unitaryEquiv (onFirst (κ := E) (qftOn4n n))
                (unitaryEquiv (onFirst (κ := E) enc) ψ)) := by
      simp only [mul_assoc, honMul, unitaryEquiv_mul, map_sub]
    rw [hfact, LinearIsometryEquiv.norm_map]
    -- Show `enc ψ` has `(X, w) = 0` and its `2n`-slice equals `2^n • ψ'(·, m, c₁, c₂)`
    have henc_apply : ∀ (x : Fin (4 * n) → Bool) (m : E),
        (unitaryEquiv (onFirst (κ := E) enc) ψ).ofLp (x, m) =
          if (split4nEquiv n x).2 = (fun _ => false) then
            (2 ^ n : ℂ) * ψ'.ofLp (x ∘ lift2nEmb n, (m, c₁, c₂))
          else 0 := by
      intro x m
      rw [unitaryEquiv_apply, Cslib.Quantum.coe_onFirst, Matrix.kronecker_one_mulVec_apply,
        mulVec, dotProduct]
      let x₀ : Fin (4 * n) → Bool :=
        (layout4nEquiv n).symm
          (bitRev n ((addConstPerm n c₂).symm (bitRev n (layout4nEquiv n x).1)),
            (layout4nEquiv n x).2)
      have henc_entry : ∀ y, (enc : Matrix _ _ ℂ) x y =
          if y = x₀ then
            ZMod.stdAddChar (bitsEquivZMod n (bitRev n (layout4nEquiv n x₀).1) * c₁)
          else 0 := by
        intro y
        rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single y]
        · rw [classicalPhaseMSBOn4n_matrix_apply, ite_eq_left rfl, addConstMSBOn4n_apply]
          have hiff : (x = fun q => if h : q.val % 4 = 0 then
              bitRev n (addConstPerm n c₂ (bitRev n (fun k => y ⟨4 * k.val, by omega⟩)))
                ⟨q.val / 4, by omega⟩ else y q) ↔ y = x₀ := by
            constructor
            · intro hx
              apply (layout4nEquiv n).injective
              simp only [x₀, Equiv.apply_symm_apply]
              apply Prod.ext
              · funext k
                have hk := congrFun hx ⟨4 * k.val, by omega⟩
                have hm : (4 * k.val) % 4 = 0 := by omega
                have hd : (4 * k.val) / 4 = k.val := by omega
                simp only [hm, ↓reduceDIte] at hk
                have ha : (layout4nEquiv n x).1 =
                    bitRev n (addConstPerm n c₂ (bitRev n (layout4nEquiv n y).1)) := by
                  funext j
                  have hj := congrFun hx ⟨4 * j.val, by omega⟩
                  have hmj : (4 * j.val) % 4 = 0 := by omega
                  have hdj : (4 * j.val) / 4 = j.val := by omega
                  simp only [hmj, ↓reduceDIte] at hj
                  change x ⟨4 * j.val, by omega⟩ = _
                  rw [hj]
                  exact congrArg
                    (bitRev n (addConstPerm n c₂ (bitRev n (layout4nEquiv n y).1))) (Fin.ext hdj)
                have h1 := congrArg (bitRev n) ha
                rw [bitRev_involutive] at h1
                have h2 := (Equiv.eq_symm_apply (addConstPerm n c₂)).mpr h1.symm
                have h3 := congrArg (bitRev n) h2
                rw [bitRev_involutive] at h3
                exact congrFun h3 k
              · funext k
                have h1k := congrFun hx ⟨4 * k.val + 1, by omega⟩
                have h2k := congrFun hx ⟨4 * k.val + 2, by omega⟩
                have h3k := congrFun hx ⟨4 * k.val + 3, by omega⟩
                simp only [show (4 * k.val + 1) % 4 ≠ 0 by omega,
                  show (4 * k.val + 2) % 4 ≠ 0 by omega,
                  show (4 * k.val + 3) % 4 ≠ 0 by omega, ↓reduceDIte] at h1k h2k h3k
                exact Prod.ext h1k.symm (Prod.ext h2k.symm h3k.symm)
            · intro hy; subst hy
              funext q
              by_cases h0 : q.val % 4 = 0
              · rw [dite_eq_left h0]
                have h1' : (fun k : Fin n => x₀ ⟨4 * k.val, by omega⟩) =
                    bitRev n ((addConstPerm n c₂).symm (bitRev n (layout4nEquiv n x).1)) := by
                  funext k
                  exact congrFun (congrArg Prod.fst ((layout4nEquiv n).apply_symm_apply _)) k
                rw [h1', bitRev_involutive, Equiv.apply_symm_apply, bitRev_involutive]
                change x q = x ⟨4 * (q.val / 4), by omega⟩
                congr 1; exact Fin.ext (by dsimp only; omega)
              · rw [dite_eq_right h0]
                have h2k := congrFun (congrArg Prod.snd ((layout4nEquiv n).apply_symm_apply
                  (bitRev n ((addConstPerm n c₂).symm (bitRev n (layout4nEquiv n x).1)),
                    (layout4nEquiv n x).2))) ⟨q.val / 4, by omega⟩
                rcases (show q.val % 4 = 1 ∨ q.val % 4 = 2 ∨ q.val % 4 = 3 by omega) with h | h | h
                · have hf : (⟨4 * (q.val / 4) + 1, by omega⟩ : Fin (4 * n)) = q :=
                    Fin.ext (by dsimp only; omega)
                  rw [← hf]; exact (congrArg Prod.fst h2k).symm
                · have hf : (⟨4 * (q.val / 4) + 2, by omega⟩ : Fin (4 * n)) = q :=
                    Fin.ext (by dsimp only; omega)
                  rw [← hf]; exact (congrArg (fun t => t.2.1) h2k).symm
                · have hf : (⟨4 * (q.val / 4) + 3, by omega⟩ : Fin (4 * n)) = q :=
                    Fin.ext (by dsimp only; omega)
                  rw [← hf]; exact (congrArg (fun t => t.2.2) h2k).symm
          by_cases hy : y = x₀
          · rw [ite_eq_left (hiff.mpr hy), ite_eq_left hy, one_mul, hy]
          · rw [ite_eq_right (fun h => hy (hiff.mp h)), ite_eq_right hy, zero_mul]
        · intro w _ hw; rw [classicalPhaseMSBOn4n_matrix_apply, ite_eq_right hw, mul_zero]
        · simp
      rw [Finset.sum_eq_single x₀]
      · rw [henc_entry x₀, ite_eq_left rfl]
        have hx0_bits : bitsEquivZMod n (bitRev n (layout4nEquiv n x₀).1) =
            bitsEquivZMod n (meshedEquiv n (x ∘ lift2nEmb n)).1 - c₂ := by
          rw [meshedEquiv_lift2n_fst]
          simp only [x₀, Equiv.apply_symm_apply]
          rw [bitRev_involutive n, addConstPerm_symm_apply, Equiv.apply_symm_apply]
        by_cases hxw : (split4nEquiv n x).2 = (fun _ => false)
        · rw [ite_eq_left hxw, uniformizedState_apply]
          by_cases hb : (meshedEquiv n (x ∘ lift2nEmb n)).2 = (fun _ => false)
          · rw [ite_eq_left hb, ampS_eq_ofLp]
            have hx0_eq : x₀ = (split4nEquiv n).symm
                ((meshedEquiv n).symm
                  ((bitsEquivZMod n).symm (bitsEquivZMod n (meshedEquiv n (x ∘ lift2nEmb n)).1 -
                    c₂), fun _ => false), fun _ => false) := by
              apply (layout4nEquiv n).injective
              apply Prod.ext
              · funext k
                have h1 : (layout4nEquiv n x₀).1 k =
                    bitRev n ((bitsEquivZMod n).symm
                      (bitsEquivZMod n (meshedEquiv n (x ∘ lift2nEmb n)).1 - c₂)) k := by
                  rw [meshedEquiv_lift2n_fst]
                  simp only [x₀, Equiv.apply_symm_apply, addConstPerm_symm_apply]
                rw [h1, bitRev_apply]
                have hlt : (4 * k.val : ℕ) = (lift2nEmb n (aWire n k.rev) : ℕ) := by
                  simp only [lift2nEmb_val, aWire_val, Fin.val_rev]; omega
                have hfin : (⟨4 * k.val, by omega⟩ : Fin (4 * n)) = lift2nEmb n (aWire n k.rev) :=
                  Fin.ext hlt
                change _ = (split4nEquiv n).symm _ ⟨4 * k.val, by omega⟩
                rw [hfin]
                change _ = ((split4nEquiv n ((split4nEquiv n).symm _)).1 (aWire n k.rev))
                rw [Equiv.apply_symm_apply]
                dsimp only
                rw [meshedEquiv_symm_aWire]
              · funext k
                have h2 : (layout4nEquiv n x₀).2 k = (layout4nEquiv n x).2 k := by simp [x₀]
                rw [h2]
                have hxb : x ⟨4 * k.val + 1, by omega⟩ = false := by
                  have := congrFun hb k
                  change x (lift2nEmb n (bWire n k)) = false at this
                  have hf : lift2nEmb n (bWire n k) = ⟨4 * k.val + 1, by omega⟩ :=
                    Fin.ext (by simp only [lift2nEmb_val, bWire_val]; omega)
                  rwa [hf] at this
                have hxx : x ⟨4 * k.val + 2, by omega⟩ = false := by
                  have := congrFun hxw ⟨2 * k.val, by omega⟩
                  change x ⟨4 * ((2 * k.val) / 2) + (2 * k.val) % 2 + 2, _⟩ = false at this
                  have hf : (⟨4 * ((2 * k.val) / 2) + (2 * k.val) % 2 + 2, by omega⟩ :
                      Fin (4 * n)) = ⟨4 * k.val + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rwa [hf] at this
                have hxw' : x ⟨4 * k.val + 3, by omega⟩ = false := by
                  have := congrFun hxw ⟨2 * k.val + 1, by omega⟩
                  change x ⟨4 * ((2 * k.val + 1) / 2) + (2 * k.val + 1) % 2 + 2, _⟩ = false at this
                  have hf : (⟨4 * ((2 * k.val + 1) / 2) + (2 * k.val + 1) % 2 + 2, by omega⟩ :
                      Fin (4 * n)) = ⟨4 * k.val + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rwa [hf] at this
                have hrb : (split4nEquiv n).symm ((meshedEquiv n).symm
                    ((bitsEquivZMod n).symm
                      (bitsEquivZMod n (meshedEquiv n (x ∘ lift2nEmb n)).1 - c₂), fun _ => false),
                    fun _ => false) ⟨4 * k.val + 1, by omega⟩ = false := by
                  have hf : (⟨4 * k.val + 1, by omega⟩ : Fin (4 * n)) = lift2nEmb n (bWire n k) :=
                    Fin.ext (by simp only [lift2nEmb_val, bWire_val]; omega)
                  rw [hf]
                  change ((split4nEquiv n ((split4nEquiv n).symm _)).1 (bWire n k)) = false
                  rw [Equiv.apply_symm_apply]
                  dsimp only
                  rw [meshedEquiv_symm_bWire]
                have hrx : (split4nEquiv n).symm ((meshedEquiv n).symm
                    ((bitsEquivZMod n).symm
                      (bitsEquivZMod n (meshedEquiv n (x ∘ lift2nEmb n)).1 - c₂), fun _ => false),
                    fun _ => false) ⟨4 * k.val + 2, by omega⟩ = false :=
                  split4nEquiv_symm_mod2 n _ k
                have hrw : (split4nEquiv n).symm ((meshedEquiv n).symm
                    ((bitsEquivZMod n).symm
                      (bitsEquivZMod n (meshedEquiv n (x ∘ lift2nEmb n)).1 - c₂), fun _ => false),
                    fun _ => false) ⟨4 * k.val + 3, by omega⟩ = false :=
                  split4nEquiv_symm_mod3 n _ k
                change (x ⟨4 * k.val + 1, _⟩, x ⟨4 * k.val + 2, _⟩, x ⟨4 * k.val + 3, _⟩) =
                  ((split4nEquiv n).symm _ ⟨4 * k.val + 1, _⟩,
                   (split4nEquiv n).symm _ ⟨4 * k.val + 2, _⟩,
                   (split4nEquiv n).symm _ ⟨4 * k.val + 3, _⟩)
                rw [hxb, hxx, hxw', hrb, hrx, hrw]
            dsimp only [ψ₂, restrict4nStateTo2n, WithLp.ofLp_toLp]
            rw [hx0_bits, ← hx0_eq]
            have h2nc : (2 ^ n : ℂ) * (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
              have hne : (2 ^ n : ℂ) ≠ 0 := by positivity
              push_cast; exact mul_inv_cancel₀ hne
            change ZMod.stdAddChar _ * ψ.ofLp (x₀, m) =
              (2 ^ n : ℂ) * ((((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) * ψ.ofLp (x₀, m) * ZMod.stdAddChar _)
            rw [← mul_assoc, ← mul_assoc, h2nc, one_mul, mul_comm]
          · rw [ite_eq_right hb, mul_zero]
            have hex : ∃ k : Fin n, x ⟨4 * k.val + 1, by omega⟩ = true := by
              by_contra hall; push Not at hall
              apply hb; funext k
              have hf : lift2nEmb n (bWire n k) = ⟨4 * k.val + 1, by omega⟩ :=
                Fin.ext (by simp only [lift2nEmb_val, bWire_val]; omega)
              change x (lift2nEmb n (bWire n k)) = false
              rw [hf]; exact Bool.eq_false_iff.mpr (hall k)
            obtain ⟨k, hk⟩ := hex
            have hx0_b : x₀ ⟨4 * k.val + 1, by omega⟩ = true := by
              have h2 := congrArg Prod.fst (congrFun (show (layout4nEquiv n x₀).2 =
                (layout4nEquiv n x).2 by simp [x₀]) k)
              exact h2.trans hk
            have ha : (⟨4 * k.val + 1, by omega⟩ : Fin (4 * n)) ∈ classicalAddAncSet n := by
              rw [mem_classicalAddAncSet_iff]; dsimp only; omega
            rw [hanc x₀ m ⟨_, ha, hx0_b⟩, mul_zero]
        · rw [ite_eq_right hxw]
          have hex : ∃ q : Fin (2 * n), x ⟨4 * (q.val / 2) + q.val % 2 + 2, by omega⟩ = true := by
            by_contra hall; push Not at hall
            exact hxw (funext fun q => Bool.eq_false_iff.mpr (hall q))
          obtain ⟨q, hq⟩ := hex
          let a : Fin (4 * n) := ⟨4 * (q.val / 2) + q.val % 2 + 2, by omega⟩
          have ha : a ∈ classicalAddAncSet n := by
            rw [mem_classicalAddAncSet_iff]; dsimp only [a]; omega
          have hx0_a : x₀ a = true := by
            have h2k := congrFun (show (layout4nEquiv n x₀).2 =
              (layout4nEquiv n x).2 by simp [x₀]) ⟨q.val / 2, by omega⟩
            by_cases hqm : q.val % 2 = 0
            · have hf : (⟨4 * (q.val / 2) + 2, by omega⟩ : Fin (4 * n)) = a :=
                Fin.ext (by dsimp only [a]; omega)
              have hstep : x₀ ⟨4 * (q.val / 2) + 2, by omega⟩ =
                  x ⟨4 * (q.val / 2) + 2, by omega⟩ := congrArg (fun t => t.2.1) h2k
              rw [← hf, hstep, hf]; exact hq
            · have hf : (⟨4 * (q.val / 2) + 3, by omega⟩ : Fin (4 * n)) = a :=
                Fin.ext (by dsimp only [a]; omega)
              have hstep : x₀ ⟨4 * (q.val / 2) + 3, by omega⟩ =
                  x ⟨4 * (q.val / 2) + 3, by omega⟩ := congrArg (fun t => t.2.2) h2k
              rw [← hf, hstep, hf]; exact hq
          rw [hanc x₀ m ⟨a, ha, hx0_a⟩, mul_zero]
      · intro y _ hy; rw [henc_entry y, ite_eq_right hy, zero_mul]
      · simp
    -- Expand the norm-squared on `4n` qubits and collapse to `(z, fun _ => false)`
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [Fintype.sum_equiv (split4nEquiv n)
      (fun y => ∑ m : E, ‖(unitaryEquiv (onFirst (κ := E) (lift2nUnitary U))
            (unitaryEquiv (onFirst (κ := E) enc) ψ) -
          unitaryEquiv (onFirst (κ := E) (qftOn4n n))
            (unitaryEquiv (onFirst (κ := E) enc) ψ)).ofLp (y, m)‖ ^ 2)
      (fun zw => ∑ m : E, ‖(unitaryEquiv (onFirst (κ := E) (lift2nUnitary U))
            (unitaryEquiv (onFirst (κ := E) enc) ψ) -
          unitaryEquiv (onFirst (κ := E) (qftOn4n n))
            (unitaryEquiv (onFirst (κ := E) enc) ψ)).ofLp ((split4nEquiv n).symm zw, m)‖ ^ 2)
      (fun y => by simp only [Equiv.symm_apply_apply])]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single (fun _ : Fin (2 * n) => false)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hcoord :
          (unitaryEquiv (onFirst (κ := E) (lift2nUnitary U))
                (unitaryEquiv (onFirst (κ := E) enc) ψ) -
              unitaryEquiv (onFirst (κ := E) (qftOn4n n))
                (unitaryEquiv (onFirst (κ := E) enc) ψ)).ofLp
              ((split4nEquiv n).symm (z, fun _ => false), m) =
            (2 ^ n : ℂ) *
              (unitaryEquiv (onFirst (κ := E × ZMod (2 ^ n) × ZMod (2 ^ n)) U) ψ' -
                unitaryEquiv (onFirst (κ := E × ZMod (2 ^ n) × ZMod (2 ^ n)) (qftAB n)) ψ').ofLp
                (z, (m, c₁, c₂)) := by
        have hlift_act : ∀ V : unitaryGroup (Fin (2 * n) → Bool) ℂ,
            (unitaryEquiv (onFirst (κ := E) (lift2nUnitary V))
                (unitaryEquiv (onFirst (κ := E) enc) ψ)).ofLp
                ((split4nEquiv n).symm (z, fun _ => false), m) =
              (2 ^ n : ℂ) *
                (unitaryEquiv (onFirst (κ := E × ZMod (2 ^ n) × ZMod (2 ^ n)) V) ψ').ofLp
                  (z, (m, c₁, c₂)) := fun V => by
          conv_lhs =>
            rw [unitaryEquiv_apply, Cslib.Quantum.coe_onFirst, Matrix.kronecker_one_mulVec_apply]
          conv_rhs =>
            rw [unitaryEquiv_apply, Cslib.Quantum.coe_onFirst, Matrix.kronecker_one_mulVec_apply]
          rw [mulVec, mulVec, dotProduct, dotProduct, Finset.mul_sum]
          rw [Fintype.sum_equiv (split4nEquiv n)
            (fun x => (lift2nUnitary V : Matrix _ _ ℂ)
                ((split4nEquiv n).symm (z, fun _ => false)) x *
              (unitaryEquiv (onFirst (κ := E) enc) ψ).ofLp (x, m))
            (fun zw => (lift2nUnitary V : Matrix _ _ ℂ) ((split4nEquiv n).symm (z, fun _ => false))
              ((split4nEquiv n).symm zw) *
              (unitaryEquiv (onFirst (κ := E) enc) ψ).ofLp ((split4nEquiv n).symm zw, m))
            (fun x => by simp only [Equiv.symm_apply_apply])]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun z' _ => ?_
          rw [Finset.sum_eq_single (fun _ : Fin (2 * n) => false)]
          · rw [lift2nUnitary_apply, henc_apply]
            simp only [Equiv.apply_symm_apply, ↓reduceIte]
            have hf1 : ((split4nEquiv n).symm (z, fun _ => false)) ∘ lift2nEmb n = z :=
              congrArg Prod.fst ((split4nEquiv n).apply_symm_apply (z, fun _ => false))
            have hf2 : ((split4nEquiv n).symm (z', fun _ => false)) ∘ lift2nEmb n = z' :=
              congrArg Prod.fst ((split4nEquiv n).apply_symm_apply (z', fun _ => false))
            rw [hf1, hf2]; ring
          · intro w _ hw
            rw [lift2nUnitary_apply]
            simp only [Equiv.apply_symm_apply, ite_eq_right (Ne.symm hw), zero_mul]
          · simp
        simp only [WithLp.ofLp_sub, Pi.sub_apply, qftOn4n_eq, hlift_act U, hlift_act (qftAB n),
          mul_sub]
      rw [hcoord, norm_mul, mul_pow]
      have h2n_norm : ‖(2 ^ n : ℂ)‖ = (2 ^ n : ℝ) := by
        rw [norm_pow, Complex.norm_ofNat]
      rw [h2n_norm]
    · intro w _ hw
      refine Finset.sum_eq_zero fun m _ => ?_
      have hzero : ∀ V : unitaryGroup (Fin (2 * n) → Bool) ℂ,
          (unitaryEquiv (onFirst (κ := E) (lift2nUnitary V))
              (unitaryEquiv (onFirst (κ := E) enc) ψ)).ofLp
              ((split4nEquiv n).symm (z, w), m) = 0 := fun V => by
        rw [unitaryEquiv_apply, Cslib.Quantum.coe_onFirst, Matrix.kronecker_one_mulVec_apply,
          mulVec, dotProduct]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [lift2nUnitary_apply, henc_apply]
        by_cases hx2 : (split4nEquiv n x).2 = (fun _ => false)
        · have hne : (split4nEquiv n ((split4nEquiv n).symm (z, w))).2 ≠ (split4nEquiv n x).2 := by
            rw [Equiv.apply_symm_apply, hx2]; exact hw
          rw [ite_eq_right hne, zero_mul]
        · rw [ite_eq_right hx2, mul_zero]
      simp [qftOn4n_eq, hzero U, hzero (qftAB n)]
    · simp
  -- Step 2: Sum over `(c₁, c₂)` to recover `‖(U - QFT_AB) ψ'‖² ≤ ε²`
  simp_rw [hslice]
  have hsum_eq :
      ((2 ^ n : ℝ) ^ 2)⁻¹ *
          ∑ c₁ : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n),
            (2 ^ n : ℝ) ^ 2 *
              ∑ z : Fin (2 * n) → Bool, ∑ m : E,
                ‖(unitaryEquiv (onFirst (κ := E × ZMod (2 ^ n) × ZMod (2 ^ n)) U) ψ' -
                  unitaryEquiv (onFirst (κ := E × ZMod (2 ^ n) × ZMod (2 ^ n)) (qftAB n)) ψ').ofLp
                    (z, (m, c₁, c₂))‖ ^ 2 =
        ‖unitaryEquiv (onFirst (κ := E × ZMod (2 ^ n) × ZMod (2 ^ n)) (qftAB n)) ψ' -
          unitaryEquiv (onFirst (κ := E × ZMod (2 ^ n) × ZMod (2 ^ n)) U) ψ'‖ ^ 2 := by
    simp_rw [← Finset.mul_sum]
    have hinv : ((2 ^ n : ℝ) ^ 2)⁻¹ * (2 ^ n : ℝ) ^ 2 = 1 :=
      inv_mul_cancel₀ (by positivity)
    rw [← mul_assoc, hinv, one_mul, norm_sub_rev, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    let g : (Fin (2 * n) → Bool) → E → ZMod (2 ^ n) → ZMod (2 ^ n) → ℝ := fun z m c₁ c₂ =>
      ‖(unitaryEquiv (onFirst (κ := E × ZMod (2 ^ n) × ZMod (2 ^ n)) U) ψ' -
        unitaryEquiv (onFirst (κ := E × ZMod (2 ^ n) × ZMod (2 ^ n)) (qftAB n)) ψ').ofLp
          (z, (m, c₁, c₂))‖ ^ 2
    change ∑ c₁, ∑ c₂, ∑ z, ∑ m, g z m c₁ c₂ = ∑ z, ∑ m, ∑ c₁, ∑ c₂, g z m c₁ c₂
    calc ∑ c₁, ∑ c₂, ∑ z, ∑ m, g z m c₁ c₂
        = ∑ c₁, ∑ z, ∑ c₂, ∑ m, g z m c₁ c₂ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ z, ∑ c₁, ∑ c₂, ∑ m, g z m c₁ c₂ := Finset.sum_comm
      _ = ∑ z, ∑ c₁, ∑ m, ∑ c₂, g z m c₁ c₂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ z, ∑ m, ∑ c₁, ∑ c₂, g z m c₁ c₂ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hsum_eq]
  have hle :
      ‖unitaryEquiv (onFirst (κ := E × ZMod (2 ^ n) × ZMod (2 ^ n)) (qftAB n)) ψ' -
          unitaryEquiv (onFirst (κ := E × ZMod (2 ^ n) × ZMod (2 ^ n)) U) ψ'‖ ≤ ε := by
    have hsd := (lemma_aqft_uniform_one hn hε0 hε1).2.2 (E × ZMod (2 ^ n) × ZMod (2 ^ n))
    refine le_trans ?_ hsd
    rw [stateDist_eq_sSup]
    refine le_csSup ?_ ⟨ψ', hψ'S, rfl⟩
    refine ⟨2, ?_⟩
    rintro r ⟨χ, hχ, rfl⟩
    have hχ1 : ‖χ‖ = 1 := (mem_stateSetS_iff n).mp ((mem_uniformStateSetS_iff n).mp hχ).1 |>.1
    calc ‖unitaryEquiv (onFirst (κ := E × ZMod (2 ^ n) × ZMod (2 ^ n)) (qftAB n)) χ -
            unitaryEquiv (onFirst (κ := E × ZMod (2 ^ n) × ZMod (2 ^ n)) U) χ‖
        ≤ ‖unitaryEquiv (onFirst (κ := E × ZMod (2 ^ n) × ZMod (2 ^ n)) (qftAB n)) χ‖ +
            ‖unitaryEquiv (onFirst (κ := E × ZMod (2 ^ n) × ZMod (2 ^ n)) U) χ‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hχ1]; norm_num
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- **Theorem 1.2 (`thm_QFT_1D`, `eq:AQFT_def`)**: For every `n ≥ 1` and `0 < ε < 1`, the explicit
family of `4n`-qubit 1D nearest-neighbor dynamic circuits `aqftGeneralCircuit n ε c₁ c₂` (keyed by
uniformly random classical `(c₁, c₂) ∈ ZMod (2 ^ n)²`) satisfies:
1. Worst-case 1D circuit depth `≤ 16917 * log(n / ε²) + 18380` (and pure
   `≤ 43555 * log(n / ε²)` for `n ≥ 2`);
2. For every finite reference system `E` and every density matrix `ρ` supported on `|0⟩_{BXw}`,
   the deferred-measurement randomized dynamic channel `aqftGeneralChannel n ε` satisfies
   `½ ‖aqftGeneralChannel n ε ρ - (QFT_{4n} ⊗ I_E)(ρ)‖₁ ≤ ε`;
3. For every unit pure state `ψ` supported on `|0⟩_{BXw}`, the coherent mean-square Euclidean
   approximation error over `(c₁, c₂)` is at most `ε²`. -/
theorem theorem_aqft_general {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ c₁ c₂ : ZMod (2 ^ n),
      ((aqftGeneralCircuit n ε c₁ c₂).depth : ℝ) ≤ 16917 * Real.log ((n : ℝ) / ε ^ 2) + 18380) ∧
    (2 ≤ n → ∀ c₁ c₂ : ZMod (2 ^ n),
      ((aqftGeneralCircuit n ε c₁ c₂).depth : ℝ) ≤ 43555 * Real.log ((n : ℝ) / ε ^ 2)) ∧
    (∀ (E : Type) [Fintype E] [DecidableEq E]
      (ρ : Matrix ((Fin (4 * n) → Bool) × E) ((Fin (4 * n) → Bool) × E) ℂ),
      IsDensityMatrix ρ →
      DynamicLineCircuit.SupportedOnAncZero (classicalAddAncSet n) ρ →
      (1 / 2 : ℝ) *
        (aqftGeneralChannel n ε ρ - unitaryChannel (onFirst (κ := E) (qftOn4n n)) ρ).traceNorm ≤
          ε) ∧
    (∀ (E : Type) [Fintype E] [DecidableEq E]
      (ψ : EuclideanSpace ℂ ((Fin (4 * n) → Bool) × E)),
      ‖ψ‖ = 1 →
      (∀ x e, (∃ a ∈ classicalAddAncSet n, x a = true) → ψ.ofLp (x, e) = 0) →
      ((2 ^ n : ℝ) ^ 2)⁻¹ *
        ∑ c₁ : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n),
          ‖unitaryEquiv (onFirst (κ := E) (aqftGeneralUnitary n ε c₁ c₂)) ψ -
            unitaryEquiv (onFirst (κ := E) (qftOn4n n)) ψ‖ ^ 2 ≤ ε ^ 2) := by
  refine ⟨fun c₁ c₂ => aqftGeneralCircuit_depth_le hn hε0 hε1 c₁ c₂, ?_, ?_,
    fun E _ _ ψ hnorm hanc => aqftGeneral_mean_sq_err_le hn hε0 hε1 hnorm hanc⟩
  · intro hn2 c₁ c₂
    have h1 := aqftGeneralCircuit_depth_le hn hε0 hε1 c₁ c₂
    have hge2 : (2 : ℝ) ≤ (n : ℝ) / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hε2 : ε ^ 2 < 1 := by nlinarith
      nlinarith
    have hlog_ge : (0.69 : ℝ) ≤ Real.log ((n : ℝ) / ε ^ 2) :=
      le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hge2)
    linarith
  · intro E _ _ ρ hρ hsupp
    -- First prove the pure-state bound for any unit `ψ` supported on `|0⟩_{BXw}`
    have hpure : ∀ ψ : EuclideanSpace ℂ ((Fin (4 * n) → Bool) × E),
        ‖ψ‖ = 1 →
        (∀ x e, (∃ a ∈ classicalAddAncSet n, x a = true) → ψ.ofLp (x, e) = 0) →
        (1 / 2 : ℝ) *
          (aqftGeneralChannel n ε (pureState ψ) -
            unitaryChannel (onFirst (κ := E) (qftOn4n n)) (pureState ψ)).traceNorm ≤ ε := by
      intro ψ hnorm hanc
      have hsupp_ψ :
          DynamicLineCircuit.SupportedOnAncZero (classicalAddAncSet n) (pureState ψ) := by
        rw [DynamicLineCircuit.supportedOnAncZero_iff]
        intro p q hpq
        rw [pureState_apply]
        rcases hpq with hp | hq
        · rw [hanc p.1 p.2 hp, zero_mul]
        · rw [hanc q.1 q.2 hq, star_zero, mul_zero]
      -- Step-wise trace-norm bound for each key `(c₁, c₂)` via CPTP contractivity
      have hkey : ∀ c₁ c₂ : ZMod (2 ^ n),
          (1 / 2 : ℝ) *
            ((aqftGeneralCircuit n ε c₁ c₂).applyChannelExt (pureState ψ) -
              unitaryChannel (onFirst (κ := E) (qftOn4n n)) (pureState ψ)).traceNorm ≤
            ‖unitaryEquiv (onFirst (κ := E) (aqftGeneralUnitary n ε c₁ c₂)) ψ -
              unitaryEquiv (onFirst (κ := E) (qftOn4n n)) ψ‖ := by
        intro c₁ c₂
        let C12 := (DynamicLineCircuit.ofLineCircuit (classicalPhaseMSBOn4n n c₁)).seq
          (classicalAddMSBDynamicCircuit n c₂)
        let C3 := DynamicLineCircuit.ofLineCircuit (aqftUniformCircuit n ε 1).lift2nTo4n
        let C45 := (DynamicLineCircuit.ofLineCircuit (classicalPhaseLSBOn4n n (-c₂))).seq
          (classicalAddDynamicCircuit n c₁)
        let U12 := addConstMSBOn4n n c₂ * (classicalPhaseMSBOn4n n c₁).matrix
        let U3 := lift2nUnitary (aqftUniformCircuit n ε 1).matrix
        let U45 := addConstLSBOn4n n c₁ * (classicalPhaseLSBOn4n n (-c₂)).matrix
        have hC_apply : (aqftGeneralCircuit n ε c₁ c₂).applyChannelExt (pureState ψ) =
            C45.applyChannelExt (C3.applyChannelExt (C12.applyChannelExt (pureState ψ))) := by
          unfold aqftGeneralCircuit
          have hnil : ∀ M : Matrix ((Fin (4 * n) → Bool) × E) ((Fin (4 * n) → Bool) × E) ℂ,
              (DynamicLineCircuit.ofLineCircuit ([] : LineCircuit (4 * n))).applyChannelExt M = M :=
            fun M => by
              rw [DynamicLineCircuit.applyChannelExt_ofLineCircuit, LineCircuit.matrix_nil,
                unitaryChannel_eq_mul]
              simp [Cslib.Quantum.coe_onFirst]
          simp only [DynamicLineCircuit.seqList_cons, DynamicLineCircuit.seqList_nil,
            DynamicLineCircuit.applyChannelExt_seq, hnil, C12, C3, C45]
        have h12_imp : C12.ImplementsUnitary (classicalAddAncSet n) U12 :=
          (DynamicLineCircuit.implementsUnitary_ofLineCircuit _ _).seq
            (preservesAncZero_classicalPhaseMSBOn4n n c₁)
            (classicalAddMSBDynamicCircuit_implementsUnitary n c₂)
        have h45_imp : C45.ImplementsUnitary (classicalAddAncSet n) U45 :=
          (DynamicLineCircuit.implementsUnitary_ofLineCircuit _ _).seq
            (preservesAncZero_classicalPhaseLSBOn4n n (-c₂))
            (classicalAddDynamicCircuit_implementsUnitary n c₁)
        have h12_pres : DynamicLineCircuit.PreservesAncZero (classicalAddAncSet n) U12 := by
          rw [DynamicLineCircuit.preservesAncZero_iff]
          intro y x hx ⟨a, ha, hya⟩
          rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
          · rw [classicalPhaseMSBOn4n_matrix_apply, ite_eq_left rfl]
            have h0 := (DynamicLineCircuit.preservesAncZero_iff _ _).mp
              (addConstMSBOn4n_preservesAncZero n c₂) y x hx ⟨a, ha, hya⟩
            rw [h0, zero_mul]
          · intro w _ hw; rw [classicalPhaseMSBOn4n_matrix_apply, ite_eq_right hw, mul_zero]
          · simp
        rw [DynamicLineCircuit.implementsUnitary_iff] at h12_imp h45_imp
        have h12_act : C12.applyChannelExt (pureState ψ) =
            pureState (unitaryEquiv (onFirst (κ := E) U12) ψ) := by
          rw [h12_imp E _ hsupp_ψ, unitaryChannel_pureState]
        have h3_act : C3.applyChannelExt (pureState (unitaryEquiv (onFirst (κ := E) U12) ψ)) =
            pureState (unitaryEquiv (onFirst (κ := E) U3)
              (unitaryEquiv (onFirst (κ := E) U12) ψ)) := by
          rw [DynamicLineCircuit.applyChannelExt_ofLineCircuit, LineCircuit.matrix_lift2nTo4n,
            unitaryChannel_pureState]
        have hsupp_12 : DynamicLineCircuit.SupportedOnAncZero (classicalAddAncSet n)
            (pureState (unitaryEquiv (onFirst (κ := E) U12) ψ)) := by
          rw [← unitaryChannel_pureState]
          exact DynamicLineCircuit.supportedOnAncZero_unitaryChannel h12_pres hsupp_ψ
        have hsupp_qft12 : DynamicLineCircuit.SupportedOnAncZero (classicalAddAncSet n)
            (pureState (unitaryEquiv (onFirst (κ := E) (qftOn4n n))
              (unitaryEquiv (onFirst (κ := E) U12) ψ))) := by
          rw [← unitaryChannel_pureState]
          exact DynamicLineCircuit.supportedOnAncZero_unitaryChannel
            (preservesAncZero_qftOn4n n) hsupp_12
        have h45_ideal :
            C45.applyChannelExt (pureState (unitaryEquiv (onFirst (κ := E) (qftOn4n n))
              (unitaryEquiv (onFirst (κ := E) U12) ψ))) =
            unitaryChannel (onFirst (κ := E) (qftOn4n n)) (pureState ψ) := by
          rw [h45_imp E _ hsupp_qft12, unitaryChannel_pureState, unitaryChannel_pureState]
          congr 1
          have honMul : ∀ A B : unitaryGroup (Fin (4 * n) → Bool) ℂ,
              onFirst (κ := E) (A * B) = onFirst (κ := E) A * onFirst (κ := E) B := fun A B => by
            apply Subtype.ext; simp [Cslib.Quantum.coe_onFirst, ← Matrix.mul_kronecker_mul]
          rw [← unitaryEquiv_mul, ← unitaryEquiv_mul, ← honMul, ← honMul]
          ext ⟨y, e⟩
          rw [unitaryEquiv_apply, unitaryEquiv_apply, Cslib.Quantum.coe_onFirst,
            Cslib.Quantum.coe_onFirst, Matrix.kronecker_one_mulVec_apply,
            Matrix.kronecker_one_mulVec_apply, mulVec, mulVec, dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : ∀ a ∈ classicalAddAncSet n, x a = false
          · have h5 := exact_five_step_cancellation_on_ancZero n c₁ c₂ y x hx
            have hassoc : U45 * qftOn4n n * U12 =
                addConstLSBOn4n n c₁ * (classicalPhaseLSBOn4n n (-c₂)).matrix * qftOn4n n *
                  addConstMSBOn4n n c₂ * (classicalPhaseMSBOn4n n c₁).matrix := by
              simp only [U45, U12, mul_assoc]
            rw [hassoc, h5]
          · push Not at hx
            obtain ⟨a, ha, hxa⟩ := hx
            rw [hanc x e ⟨a, ha, Bool.eq_true_of_not_eq_false hxa⟩, mul_zero, mul_zero]
        let u := unitaryEquiv (onFirst (κ := E) U3) (unitaryEquiv (onFirst (κ := E) U12) ψ)
        let v := unitaryEquiv (onFirst (κ := E) (qftOn4n n)) (unitaryEquiv (onFirst (κ := E) U12) ψ)
        rw [hC_apply, h12_act, h3_act, ← h45_ideal, ← DynamicLineCircuit.applyChannelExt_sub]
        have hcontr :=
          DynamicLineCircuit.traceNorm_applyChannelExt_le C45 (pureState u - pureState v)
        have hhalf := half_traceNorm_pureState_sub_le u v
          (by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hnorm])
          (by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hnorm])
        have hnorm_eq : ‖u - v‖ =
            ‖unitaryEquiv (onFirst (κ := E) (aqftGeneralUnitary n ε c₁ c₂)) ψ -
              unitaryEquiv (onFirst (κ := E) (qftOn4n n)) ψ‖ := by
          have honMul : ∀ A B : unitaryGroup (Fin (4 * n) → Bool) ℂ,
              onFirst (κ := E) (A * B) = onFirst (κ := E) A * onFirst (κ := E) B := fun A B => by
            apply Subtype.ext; simp [Cslib.Quantum.coe_onFirst, ← Matrix.mul_kronecker_mul]
          rw [← LinearIsometryEquiv.norm_map (unitaryEquiv (onFirst (κ := E) U45)), map_sub]
          congr 1
          have h1 : unitaryEquiv (onFirst (κ := E) U45) u =
              unitaryEquiv (onFirst (κ := E) (aqftGeneralUnitary n ε c₁ c₂)) ψ := by
            simp only [u, aqftGeneralUnitary, U45, U3, U12, mul_assoc, honMul, unitaryEquiv_mul]
          have h2 : unitaryEquiv (onFirst (κ := E) U45) v =
              unitaryEquiv (onFirst (κ := E) (qftOn4n n)) ψ := by
            have hact : unitaryEquiv (onFirst (κ := E) U45) v =
                unitaryEquiv (onFirst (κ := E) (U45 * (qftOn4n n * U12))) ψ := by
              simp only [v, honMul, unitaryEquiv_mul]
            rw [hact]
            ext ⟨y, e⟩
            rw [unitaryEquiv_apply, unitaryEquiv_apply, Cslib.Quantum.coe_onFirst,
              Cslib.Quantum.coe_onFirst, Matrix.kronecker_one_mulVec_apply,
              Matrix.kronecker_one_mulVec_apply, mulVec, mulVec, dotProduct, dotProduct]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : ∀ a ∈ classicalAddAncSet n, x a = false
            · have h5 := exact_five_step_cancellation_on_ancZero n c₁ c₂ y x hx
              have hassoc : U45 * (qftOn4n n * U12) =
                  addConstLSBOn4n n c₁ * (classicalPhaseLSBOn4n n (-c₂)).matrix * qftOn4n n *
                    addConstMSBOn4n n c₂ * (classicalPhaseMSBOn4n n c₁).matrix := by
                simp only [U45, U12, mul_assoc]
              rw [hassoc, h5]
            · push Not at hx
              obtain ⟨a, ha, hxa⟩ := hx
              rw [hanc x e ⟨a, ha, Bool.eq_true_of_not_eq_false hxa⟩, mul_zero, mul_zero]
          rw [h1, h2]
        rw [← hnorm_eq]
        calc (1 / 2 : ℝ) * (C45.applyChannelExt (pureState u - pureState v)).traceNorm
            ≤ (1 / 2 : ℝ) * (pureState u - pureState v).traceNorm := by linarith
          _ ≤ ‖u - v‖ := hhalf
      -- Average over `(c₁, c₂)` and apply Cauchy–Schwarz
      have havg_eq :
          aqftGeneralChannel n ε (pureState ψ) -
              unitaryChannel (onFirst (κ := E) (qftOn4n n)) (pureState ψ) =
            ((((2 ^ n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) •
              ∑ c₁ : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n),
                ((aqftGeneralCircuit n ε c₁ c₂).applyChannelExt (pureState ψ) -
                  unitaryChannel (onFirst (κ := E) (qftOn4n n)) (pureState ψ)) := by
        rw [aqftGeneralChannel]
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_sub, nsmul_eq_mul]
        have hconst :
            ((((2 ^ n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) •
                ((2 ^ n : ℕ) • ((2 ^ n : ℕ) •
                  unitaryChannel (onFirst (κ := E) (qftOn4n n)) (pureState ψ))) =
              unitaryChannel (onFirst (κ := E) (qftOn4n n)) (pureState ψ) := by
          rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
          have h1 : ((((2 ^ n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ((2 ^ n : ℕ) : ℂ) * ((2 ^ n : ℕ) : ℂ) =
              1 := by
            have hne : (2 ^ n : ℂ) ≠ 0 := by positivity
            push_cast; field_simp [hne]
          rw [h1, one_smul]
        congr 1
        simpa [nsmul_eq_mul] using hconst.symm
      rw [havg_eq, traceNorm_smul_nonneg (by positivity)]
      have htri :
          (∑ c₁ : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n),
              ((aqftGeneralCircuit n ε c₁ c₂).applyChannelExt (pureState ψ) -
                unitaryChannel (onFirst (κ := E) (qftOn4n n)) (pureState ψ))).traceNorm ≤
            ∑ c₁ : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n),
              ((aqftGeneralCircuit n ε c₁ c₂).applyChannelExt (pureState ψ) -
                unitaryChannel (onFirst (κ := E) (qftOn4n n)) (pureState ψ)).traceNorm := by
        refine (traceNorm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum fun c₁ _ => traceNorm_sum_le _ _
      have hmean_le :
          (1 / 2 : ℝ) *
              (((2 ^ n : ℝ) ^ 2)⁻¹ *
                (∑ c₁ : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n),
                  ((aqftGeneralCircuit n ε c₁ c₂).applyChannelExt (pureState ψ) -
                    unitaryChannel (onFirst (κ := E) (qftOn4n n)) (pureState ψ))).traceNorm) ≤
            ((2 ^ n : ℝ) ^ 2)⁻¹ *
              ∑ c₁ : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n),
                ‖unitaryEquiv (onFirst (κ := E) (aqftGeneralUnitary n ε c₁ c₂)) ψ -
                  unitaryEquiv (onFirst (κ := E) (qftOn4n n)) ψ‖ := by
        have hstep :
            (1 / 2 : ℝ) *
                ∑ c₁ : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n),
                  ((aqftGeneralCircuit n ε c₁ c₂).applyChannelExt (pureState ψ) -
                    unitaryChannel (onFirst (κ := E) (qftOn4n n)) (pureState ψ)).traceNorm ≤
              ∑ c₁ : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n),
                ‖unitaryEquiv (onFirst (κ := E) (aqftGeneralUnitary n ε c₁ c₂)) ψ -
                  unitaryEquiv (onFirst (κ := E) (qftOn4n n)) ψ‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun c₁ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun c₂ _ => hkey c₁ c₂
        have hpos : 0 ≤ ((2 ^ n : ℝ) ^ 2)⁻¹ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left htri hpos, mul_le_mul_of_nonneg_left hstep hpos]
      -- Cauchy-Schwarz: `(avg f)² ≤ avg (f²) ≤ ε²`
      let f : ZMod (2 ^ n) × ZMod (2 ^ n) → ℝ := fun c =>
        ‖unitaryEquiv (onFirst (κ := E) (aqftGeneralUnitary n ε c.1 c.2)) ψ -
          unitaryEquiv (onFirst (κ := E) (qftOn4n n)) ψ‖
      have hcs :
          (((2 ^ n : ℝ) ^ 2)⁻¹ * ∑ c : ZMod (2 ^ n) × ZMod (2 ^ n), f c) ^ 2 ≤
            ((2 ^ n : ℝ) ^ 2)⁻¹ * ∑ c : ZMod (2 ^ n) × ZMod (2 ^ n), f c ^ 2 := by
        have hsq : (∑ c : ZMod (2 ^ n) × ZMod (2 ^ n), f c) ^ 2 ≤
            (2 ^ n : ℝ) ^ 2 * ∑ c : ZMod (2 ^ n) × ZMod (2 ^ n), f c ^ 2 := by
          have hnn : (0 : ℝ) ≤ ∑ a : ZMod (2 ^ n) × ZMod (2 ^ n),
              ∑ b : ZMod (2 ^ n) × ZMod (2 ^ n), (f a - f b) ^ 2 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hexp : ∑ a : ZMod (2 ^ n) × ZMod (2 ^ n),
              ∑ b : ZMod (2 ^ n) × ZMod (2 ^ n), (f a - f b) ^ 2 =
              2 * ((2 ^ n : ℝ) ^ 2 * ∑ c, f c ^ 2 - (∑ c, f c) ^ 2) := by
            have hcard : ((Finset.univ : Finset (ZMod (2 ^ n) × ZMod (2 ^ n))).card : ℝ) =
                (2 ^ n : ℝ) ^ 2 := by
              rw [Finset.card_univ, Fintype.card_prod, ZMod.card]; push_cast; ring
            have hsub : ∀ a b : ZMod (2 ^ n) × ZMod (2 ^ n),
                (f a - f b) ^ 2 = f a ^ 2 + f b ^ 2 - 2 * (f a * f b) := fun a b => by ring
            simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
              nsmul_eq_mul, hcard, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
          linarith
        have hpos : (0 : ℝ) < (2 ^ n : ℝ) ^ 2 := by positivity
        rw [mul_pow, inv_pow]
        calc (((2 ^ n : ℝ) ^ 2) ^ 2)⁻¹ * (∑ c, f c) ^ 2
            ≤ (((2 ^ n : ℝ) ^ 2) ^ 2)⁻¹ * ((2 ^ n : ℝ) ^ 2 * ∑ c, f c ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = ((2 ^ n : ℝ) ^ 2)⁻¹ * ∑ c, f c ^ 2 := by field_simp [hpos.ne']
      have havg_sq : ((2 ^ n : ℝ) ^ 2)⁻¹ * ∑ c : ZMod (2 ^ n) × ZMod (2 ^ n), f c ^ 2 ≤ ε ^ 2 := by
        rw [Fintype.sum_prod_type]
        exact aqftGeneral_mean_sq_err_le hn hε0 hε1 hnorm hanc
      have havg_le : ((2 ^ n : ℝ) ^ 2)⁻¹ * ∑ c : ZMod (2 ^ n) × ZMod (2 ^ n), f c ≤ ε := by
        exact (sq_le_sq₀ (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
          hε0.le).mp (hcs.trans havg_sq)
      rw [Fintype.sum_prod_type] at havg_le
      exact hmean_le.trans havg_le
    -- Lift from pure states to arbitrary ancilla-zero density matrices via spectral decomposition
    obtain ⟨lam, v, hlam0, hlam1, hv1, hρ_eq⟩ := exists_convex_pureState_of_isDensityMatrix hρ
    rw [DynamicLineCircuit.supportedOnAncZero_iff] at hsupp
    have hv_anc : ∀ i, 0 < lam i →
        ∀ x e, (∃ a ∈ classicalAddAncSet n, x a = true) → (v i).ofLp (x, e) = 0 := by
      intro i hi x e hax
      have hdiag : ρ (x, e) (x, e) = 0 := hsupp (x, e) (x, e) (Or.inl hax)
      rw [hρ_eq] at hdiag
      have hre := congrArg Complex.re hdiag
      simp only [Matrix.sum_apply, Matrix.smul_apply, pureState_apply, smul_eq_mul,
        Complex.zero_re, Complex.re_sum] at hre
      have hterm : ∀ j, (lam j * ((v j).ofLp (x, e) * star ((v j).ofLp (x, e)))).re =
          lam j * ‖(v j).ofLp (x, e)‖ ^ 2 := fun j => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul,
          Complex.ofReal_re]
      simp_rw [hterm] at hre
      have hle : lam i * ‖(v i).ofLp (x, e)‖ ^ 2 ≤ 0 := by
        rw [← hre]
        exact Finset.single_le_sum (f := fun j => lam j * ‖(v j).ofLp (x, e)‖ ^ 2)
          (fun j _ => mul_nonneg (hlam0 j) (sq_nonneg _)) (Finset.mem_univ i)
      have hsq0 : ‖(v i).ofLp (x, e)‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖(v i).ofLp (x, e)‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hlin_gen :
        aqftGeneralChannel n ε ρ =
          ∑ i, (lam i : ℂ) • aqftGeneralChannel n ε (pureState (v i)) := by
      rw [hρ_eq, aqftGeneralChannel]
      simp_rw [DynamicLineCircuit.applyChannelExt_sum, DynamicLineCircuit.applyChannelExt_smul]
      trans ((((2 ^ n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) •
          ∑ i, ∑ c₁ : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n),
            (lam i : ℂ) • (aqftGeneralCircuit n ε c₁ c₂).applyChannelExt (pureState (v i))
      · congr 1
        calc ∑ c₁ : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n), ∑ i,
                (lam i : ℂ) • (aqftGeneralCircuit n ε c₁ c₂).applyChannelExt (pureState (v i))
            = ∑ c₁ : ZMod (2 ^ n), ∑ i, ∑ c₂ : ZMod (2 ^ n),
                (lam i : ℂ) • (aqftGeneralCircuit n ε c₁ c₂).applyChannelExt (pureState (v i)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i, ∑ c₁ : ZMod (2 ^ n), ∑ c₂ : ZMod (2 ^ n),
                (lam i : ℂ) • (aqftGeneralCircuit n ε c₁ c₂).applyChannelExt (pureState (v i)) :=
              Finset.sum_comm
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [← Finset.smul_sum, smul_comm ((((2 ^ n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) (lam i : ℂ)]
        rfl
    have hlin_qft :
        unitaryChannel (onFirst (κ := E) (qftOn4n n)) ρ =
          ∑ i, (lam i : ℂ) • unitaryChannel (onFirst (κ := E) (qftOn4n n)) (pureState (v i)) := by
      rw [hρ_eq]
      simp only [unitaryChannel_eq_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul]
    rw [hlin_gen, hlin_qft, ← Finset.sum_sub_distrib]
    simp_rw [← smul_sub]
    calc (1 / 2 : ℝ) *
          (∑ i, (lam i : ℂ) •
            (aqftGeneralChannel n ε (pureState (v i)) -
              unitaryChannel (onFirst (κ := E) (qftOn4n n)) (pureState (v i)))).traceNorm
        ≤ (1 / 2 : ℝ) *
          ∑ i, ((lam i : ℂ) •
            (aqftGeneralChannel n ε (pureState (v i)) -
              unitaryChannel (onFirst (κ := E) (qftOn4n n)) (pureState (v i)))).traceNorm :=
          mul_le_mul_of_nonneg_left (traceNorm_sum_le _ _) (by norm_num)
      _ = ∑ i, lam i *
          ((1 / 2 : ℝ) *
            (aqftGeneralChannel n ε (pureState (v i)) -
              unitaryChannel (onFirst (κ := E) (qftOn4n n)) (pureState (v i))).traceNorm) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [traceNorm_smul_nonneg (hlam0 i)]; ring
      _ ≤ ∑ i, lam i * ε := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h0 : lam i = 0
          · rw [h0, zero_mul, zero_mul]
          · have hpos : 0 < lam i := lt_of_le_of_ne (hlam0 i) (Ne.symm h0)
            exact mul_le_mul_of_nonneg_left (hpure (v i) (hv1 i) (hv_anc i hpos)) (hlam0 i)
      _ = ε := by rw [← Finset.sum_mul, hlam1, one_mul]

/-! ### Remark 1 (`remark:randomstate`, L874–876): Markov Concentration Bound -/

/-- **Remark 1 (`remark:randomstate`, L874–876)**: for every `n ≥ 1`, `0 < ε < 1`, threshold
`t > 0`, and unit state `ψ` supported on `|0⟩_{BXw}`, at most a `1 / t²` fraction of random
shift/phase pairs `(c₁, c₂) ∈ ZMod (2 ^ n)²` incur approximation error `≥ t * ε`. -/
theorem remark_randomstate_markov {n : ℕ} {ε t : ℝ} {E : Type*} [Fintype E] [DecidableEq E]
    (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) (ht : 0 < t)
    {ψ : EuclideanSpace ℂ ((Fin (4 * n) → Bool) × E)} (hnorm : ‖ψ‖ = 1)
    (hanc : ∀ x e, (∃ a ∈ classicalAddAncSet n, x a = true) → ψ.ofLp (x, e) = 0) :
    ((Finset.univ.filter fun c : ZMod (2 ^ n) × ZMod (2 ^ n) =>
        t * ε ≤ ‖unitaryEquiv (onFirst (κ := E) (aqftGeneralUnitary n ε c.1 c.2)) ψ -
          unitaryEquiv (onFirst (κ := E) (qftOn4n n)) ψ‖).card : ℝ) / ((2 ^ n : ℝ) ^ 2) ≤
      1 / t ^ 2 := by
  let S := Finset.univ.filter fun c : ZMod (2 ^ n) × ZMod (2 ^ n) =>
    t * ε ≤ ‖unitaryEquiv (onFirst (κ := E) (aqftGeneralUnitary n ε c.1 c.2)) ψ -
      unitaryEquiv (onFirst (κ := E) (qftOn4n n)) ψ‖
  have hmean := aqftGeneral_mean_sq_err_le hn hε0 hε1 hnorm hanc
  have hsum_ge :
      (S.card : ℝ) * (t * ε) ^ 2 ≤
        ∑ c : ZMod (2 ^ n) × ZMod (2 ^ n),
          ‖unitaryEquiv (onFirst (κ := E) (aqftGeneralUnitary n ε c.1 c.2)) ψ -
            unitaryEquiv (onFirst (κ := E) (qftOn4n n)) ψ‖ ^ 2 := by
    calc (S.card : ℝ) * (t * ε) ^ 2
        = ∑ _ ∈ S, (t * ε) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ S,
            ‖unitaryEquiv (onFirst (κ := E) (aqftGeneralUnitary n ε c.1 c.2)) ψ -
              unitaryEquiv (onFirst (κ := E) (qftOn4n n)) ψ‖ ^ 2 := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hmem : t * ε ≤ _ := (Finset.mem_filter.mp hc).2
          exact pow_le_pow_left₀ (by positivity) hmem 2
      _ ≤ ∑ c : ZMod (2 ^ n) × ZMod (2 ^ n),
            ‖unitaryEquiv (onFirst (κ := E) (aqftGeneralUnitary n ε c.1 c.2)) ψ -
              unitaryEquiv (onFirst (κ := E) (qftOn4n n)) ψ‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  rw [Fintype.sum_prod_type] at hsum_ge
  have hdiv : ((S.card : ℝ) / ((2 ^ n : ℝ) ^ 2)) * (t ^ 2 * ε ^ 2) ≤ ε ^ 2 := by
    have hpos : (0 : ℝ) < (2 ^ n : ℝ) ^ 2 := by positivity
    have h1 : ((2 ^ n : ℝ) ^ 2)⁻¹ * ((S.card : ℝ) * (t * ε) ^ 2) ≤ ε ^ 2 :=
      (mul_le_mul_of_nonneg_left hsum_ge (by positivity)).trans hmean
    linarith [show ((S.card : ℝ) / ((2 ^ n : ℝ) ^ 2)) * (t ^ 2 * ε ^ 2) =
      ((2 ^ n : ℝ) ^ 2)⁻¹ * ((S.card : ℝ) * (t * ε) ^ 2) by ring]
  have ht2 : (0 : ℝ) < t ^ 2 := by positivity
  have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
  rw [le_div_iff₀ ht2]
  nlinarith

end Papers.arxiv_2504_20832
