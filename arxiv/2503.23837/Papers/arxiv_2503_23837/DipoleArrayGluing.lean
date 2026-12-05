module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Golovaty, Rostyslav Hryniv, Stanislav
   Lavrynenko, "Transmission resonances in scattering by $\delta'$-like combs", arXiv:2503.23837
   (v1), https://arxiv.org/abs/2503.23837, DOI: https://doi.org/10.1088/1751-8121/ade7da.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23837.DipoleArrayConvergence

import Mathlib.Topology.NhdsWithin
import Mathlib.Tactic.Linarith

/-!
# Scaled $n$-Dipole Array Equations and Piecewise $C^1$ Gluing

Definitions of the scaled $n$-dipole Schrödinger equation (`IsDipoleArraySchrodingerSolution`),
the zero-energy-dipole / free-gap piecewise differential equation
(`IsZeroEnergyDipoleArraySolution`), left-incident scattering asymptotics
(`HasDipoleArrayLeftAsymptotics`), array scattering amplitudes, and general $C^1$ gluing
(`piecewiseSelect_c1_gluing`) across the dipole supports $[j - \varepsilon, j + \varepsilon]$
(`main.tex`, Section 5, eqs. `(5.5)`, `(5.12)`–`(5.13)`). All results are proved under standard
Lean axioms.

## Main declarations

- `IsDipoleArraySchrodingerSolution`, `IsZeroEnergyDipoleArraySolution`,
  `HasDipoleArrayLeftAsymptotics`: classical $C^1$ scattering equations and left-incident
  plane-wave asymptotics.
- `dipoleArrayTransmissionAmp`, `dipoleArrayReflectionAmp`, `normSq_dipoleArrayTransmissionAmp`:
  transmission and reflection amplitudes $t_{n,\varepsilon}(V; k)$ and $r_{n,\varepsilon}(V; k)$.
- `dipolePiecewiseSelect`, `piecewiseSelect_c1_gluing`: piecewise selector and general $C^1$
  matching lemma across dipole intervals and free gaps.

## Source correspondence

- `main.tex`, Section 5 (`\label{sec:example}`,
  lines 834–1003, eqs. `(5.5)`, `(5.12)`–`(5.13)`).
-/

public section

namespace Papers.arxiv_2503_23837

open Complex Filter MeasureTheory Topology
open scoped ContDiff

/-! ### Scaled $n$-dipole Schrödinger equation and left scattering asymptotics -/

/-- Exact scaled $n$-dipole Schrödinger equation
$-y'' + \varepsilon^{-2} \sum_{j=0}^{n-1} V((x - j)/\varepsilon)\, y = k^2 y$
for $y \in C^1(\mathbb{R})$ on $\mathbb{R} \setminus \{j \pm \varepsilon : 0 \le j < n\}$
(`main.tex`, eqs. `(5.5)`, `(5.12)`). -/
def IsDipoleArraySchrodingerSolution (V : ℝ → ℝ) (eps k : ℝ) (n : ℕ) (y : ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 y ∧
  ∀ x : ℝ, (∀ j : ℕ, j < n → x ≠ (j : ℝ) - eps ∧ x ≠ (j : ℝ) + eps) →
    HasDerivAt (deriv y)
      (((eps : ℂ)⁻¹ ^ 2 *
          (∑ j ∈ Finset.range n, (V ((x - (j : ℝ)) / eps) : ℂ)) -
        (k : ℂ) ^ 2) * y x) x

theorem isDipoleArraySchrodingerSolution_iff (V : ℝ → ℝ) (eps k : ℝ) (n : ℕ) (y : ℝ → ℂ) :
    IsDipoleArraySchrodingerSolution V eps k n y ↔
      ContDiff ℝ 1 y ∧
      ∀ x : ℝ, (∀ j : ℕ, j < n → x ≠ (j : ℝ) - eps ∧ x ≠ (j : ℝ) + eps) →
        HasDerivAt (deriv y)
          (((eps : ℂ)⁻¹ ^ 2 *
              (∑ j ∈ Finset.range n, (V ((x - (j : ℝ)) / eps) : ℂ)) -
            (k : ℂ) ^ 2) * y x) x :=
  Iff.rfl

/-- Zero-energy-dipole / free-gap piecewise differential equation satisfied by the explicit
ansatz in `main.tex:887-895`: $-y'' + \varepsilon^{-2}\sum_{j=0}^{n-1} V((x-j)/\varepsilon) y = 0$
on the dipole interiors $\bigcup_{j=0}^{n-1} (j - \varepsilon, j + \varepsilon)$ and
$-y'' = k^2 y$ on the free gaps. -/
def IsZeroEnergyDipoleArraySolution (V : ℝ → ℝ) (eps k : ℝ) (n : ℕ) (y : ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 y ∧
  ∀ x : ℝ, (∀ j : ℕ, j < n → x ≠ (j : ℝ) - eps ∧ x ≠ (j : ℝ) + eps) →
    HasDerivAt (deriv y)
      ((if ∃ j : ℕ, j < n ∧ x ∈ Set.Ioo ((j : ℝ) - eps) ((j : ℝ) + eps) then
          (eps : ℂ)⁻¹ ^ 2 * (∑ j ∈ Finset.range n, (V ((x - (j : ℝ)) / eps) : ℂ))
        else -(k : ℂ) ^ 2) * y x) x

theorem isZeroEnergyDipoleArraySolution_iff (V : ℝ → ℝ) (eps k : ℝ) (n : ℕ) (y : ℝ → ℂ) :
    IsZeroEnergyDipoleArraySolution V eps k n y ↔
      ContDiff ℝ 1 y ∧
      ∀ x : ℝ, (∀ j : ℕ, j < n → x ≠ (j : ℝ) - eps ∧ x ≠ (j : ℝ) + eps) →
        HasDerivAt (deriv y)
          ((if ∃ j : ℕ, j < n ∧ x ∈ Set.Ioo ((j : ℝ) - eps) ((j : ℝ) + eps) then
              (eps : ℂ)⁻¹ ^ 2 * (∑ j ∈ Finset.range n, (V ((x - (j : ℝ)) / eps) : ℂ))
            else -(k : ℂ) ^ 2) * y x) x :=
  Iff.rfl

/-- Left-incident scattering asymptotics outside the dipole support array
$\bigcup_{j=0}^{n-1} [j - \varepsilon, j + \varepsilon]$ (`main.tex`, eqs. `(2.6)`, `(5.12)`):
$y(x) = e^{ikx} + r e^{-ikx}$ for $x < -\varepsilon$ and $y(x) = t e^{ikx}$ for
$x > n - 1 + \varepsilon$ (with $x > \varepsilon$ when $n = 0$). -/
def HasDipoleArrayLeftAsymptotics (t r : ℂ) (eps k : ℝ) (n : ℕ) (y : ℝ → ℂ) : Prop :=
  (∀ x : ℝ, x < -eps →
      y x = Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) +
        r * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) ∧
  (∀ x : ℝ, (if n = 0 then eps else (n : ℝ) - 1 + eps) < x →
      y x = t * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))

theorem hasDipoleArrayLeftAsymptotics_iff (t r : ℂ) (eps k : ℝ) (n : ℕ) (y : ℝ → ℂ) :
    HasDipoleArrayLeftAsymptotics t r eps k n y ↔
      (∀ x : ℝ, x < -eps →
          y x = Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) +
            r * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) ∧
      (∀ x : ℝ, (if n = 0 then eps else (n : ℝ) - 1 + eps) < x →
          y x = t * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) :=
  Iff.rfl

/-! ### Array scattering amplitudes and piecewise selector -/

/-- Transmission amplitude $t_{n,\varepsilon}(V; k) = (M_{n,\varepsilon}(V; k)_{1,1})^{-1}$
(`main.tex`, eq. `(5.13)`). -/
@[expose] noncomputable def dipoleArrayTransmissionAmp (θ η eps k : ℝ) (n : ℕ) : ℂ :=
  (arrayDipoleTransferMatrix θ η eps k n 1 1)⁻¹

/-- Reflection amplitude
$r_{n,\varepsilon}(V; k) = -(M_{n,\varepsilon}(V; k)_{1,0} / M_{n,\varepsilon}(V; k)_{1,1})$
(`main.tex`, eq. `(5.13)`). -/
@[expose] noncomputable def dipoleArrayReflectionAmp (θ η eps k : ℝ) (n : ℕ) : ℂ :=
  -(arrayDipoleTransferMatrix θ η eps k n 1 0 / arrayDipoleTransferMatrix θ η eps k n 1 1)

theorem dipoleArrayTransmissionAmp_def (θ η eps k : ℝ) (n : ℕ) :
    dipoleArrayTransmissionAmp θ η eps k n =
      (arrayDipoleTransferMatrix θ η eps k n 1 1)⁻¹ :=
  rfl

theorem dipoleArrayReflectionAmp_def (θ η eps k : ℝ) (n : ℕ) :
    dipoleArrayReflectionAmp θ η eps k n =
      -(arrayDipoleTransferMatrix θ η eps k n 1 0 / arrayDipoleTransferMatrix θ η eps k n 1 1) :=
  rfl

@[simp]
theorem normSq_dipoleArrayTransmissionAmp (θ η eps k : ℝ) (n : ℕ) :
    Complex.normSq (dipoleArrayTransmissionAmp θ η eps k n) =
      dipoleArrayTransmissionProb θ η eps k n :=
  rfl

/-- Piecewise selector stitching exterior/gap functions `extFn m` with dipole-interval
functions `intFn j` on `[j - eps, j + eps]` for `j < n`. -/
@[expose] noncomputable def dipolePiecewiseSelect
    (extFn intFn : ℕ → ℝ → ℂ) (eps : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  if x < -(1 / 2 : ℝ) then
    extFn 0 x
  else
    let j := Nat.floor (x + 1 / 2)
    if j < n then
      if x < (j : ℝ) - eps then
        extFn j x
      else if x ≤ (j : ℝ) + eps then
        intFn j x
      else
        extFn (j + 1) x
    else
      extFn n x

private lemma ite_true_eq' {α : Type*} (p : Prop) [Decidable p] (a b : α) (hp : p) :
    (if p then a else b) = a :=
  ite_eq_left_iff.mpr fun hnp => False.elim (hnp hp)

private lemma ite_false_eq' {α : Type*} (p : Prop) [Decidable p] (a b : α) (hnp : ¬ p) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun hp => False.elim (hnp hp)

private lemma floor_add_half_eq {j : ℕ} {x : ℝ}
    (hx1 : (j : ℝ) - 1 / 2 ≤ x) (hx2 : x < (j : ℝ) + 1 / 2) :
    Nat.floor (x + 1 / 2) = j := by
  rw [Nat.floor_eq_iff (by linarith)]
  exact ⟨by linarith, by linarith⟩

theorem dipolePiecewiseSelect_zero (extFn intFn : ℕ → ℝ → ℂ) (eps x : ℝ) :
    dipolePiecewiseSelect extFn intFn eps 0 x = extFn 0 x := by
  dsimp [dipolePiecewiseSelect]
  split_ifs <;> rfl

theorem dipolePiecewiseSelect_of_lt
    (extFn intFn : ℕ → ℝ → ℂ) {eps : ℝ} (heps0 : 0 < eps) (n : ℕ) {x : ℝ} (hx : x < -eps) :
    dipolePiecewiseSelect extFn intFn eps n x = extFn 0 x := by
  dsimp [dipolePiecewiseSelect]
  by_cases hhalf : x < -(1 / 2 : ℝ)
  · rw [ite_true_eq' _ _ _ hhalf]
  · rw [ite_false_eq' _ _ _ hhalf]
    have hfl : Nat.floor (x + 1 / 2) = 0 :=
      floor_add_half_eq (by linarith) (by simp only [Nat.cast_zero]; linarith)
    rw [hfl]
    by_cases hn : 0 < n
    · rw [ite_true_eq' _ _ _ hn,
        ite_true_eq' _ _ _ (by simp only [Nat.cast_zero, zero_sub]; exact hx)]
    · rw [ite_false_eq' _ _ _ hn, Nat.eq_zero_of_not_pos hn]

theorem dipolePiecewiseSelect_of_mem_dipole
    (extFn intFn : ℕ → ℝ → ℂ) {eps : ℝ} (heps1 : eps < 1 / 2) {n j : ℕ} (hj : j < n)
    {x : ℝ} (hx1 : (j : ℝ) - eps ≤ x) (hx2 : x ≤ (j : ℝ) + eps) :
    dipolePiecewiseSelect extFn intFn eps n x = intFn j x := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hnot_half : ¬ (x < -(1 / 2 : ℝ)) := by linarith
  have hfl : Nat.floor (x + 1 / 2) = j := floor_add_half_eq (by linarith) (by linarith)
  dsimp [dipolePiecewiseSelect]
  rw [ite_false_eq' _ _ _ hnot_half, hfl, ite_true_eq' _ _ _ hj,
    ite_false_eq' _ _ _ (not_lt.mpr hx1), ite_true_eq' _ _ _ hx2]

theorem dipolePiecewiseSelect_of_gap
    (extFn intFn : ℕ → ℝ → ℂ) {eps : ℝ} (heps0 : 0 < eps)
    {n j : ℕ} (hj : j < n)
    {x : ℝ} (hx1 : (j : ℝ) + eps < x) (hx2 : x < (j : ℝ) + 1 - eps) :
    dipolePiecewiseSelect extFn intFn eps n x = extFn (j + 1) x := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hnot_half : ¬ (x < -(1 / 2 : ℝ)) := by linarith
  dsimp [dipolePiecewiseSelect]
  rw [ite_false_eq' _ _ _ hnot_half]
  by_cases hmid : x < (j : ℝ) + 1 / 2
  · have hfl : Nat.floor (x + 1 / 2) = j := floor_add_half_eq (by linarith) hmid
    rw [hfl, ite_true_eq' _ _ _ hj, ite_false_eq' _ _ _ (by linarith),
      ite_false_eq' _ _ _ (not_le.mpr hx1)]
  · have hfl : Nat.floor (x + 1 / 2) = j + 1 :=
      floor_add_half_eq (by push_cast; linarith) (by push_cast; linarith)
    rw [hfl]
    by_cases hj1 : j + 1 < n
    · have hlt : x < ((j + 1 : ℕ) : ℝ) - eps := by push_cast; linarith
      rw [ite_true_eq' _ _ _ hj1, ite_true_eq' _ _ _ hlt]
    · have hjn : j + 1 = n := by omega
      rw [ite_false_eq' _ _ _ hj1, hjn]

theorem dipolePiecewiseSelect_of_right
    (extFn intFn : ℕ → ℝ → ℂ) {eps : ℝ} (heps0 : 0 < eps) (n : ℕ)
    {x : ℝ} (hx : (if n = 0 then eps else (n : ℝ) - 1 + eps) < x) :
    dipolePiecewiseSelect extFn intFn eps n x = extFn n x := by
  cases n with
  | zero => exact dipolePiecewiseSelect_zero extFn intFn eps x
  | succ m =>
    rw [ite_false_eq' _ _ _ (Nat.succ_ne_zero m)] at hx
    have hx' : (m : ℝ) + eps < x := by push_cast at hx; linarith
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hnot_half : ¬ (x < -(1 / 2 : ℝ)) := by linarith
    dsimp [dipolePiecewiseSelect]
    rw [ite_false_eq' _ _ _ hnot_half]
    by_cases hmid : x < (m : ℝ) + 1 / 2
    · have hfl : Nat.floor (x + 1 / 2) = m := floor_add_half_eq (by linarith) hmid
      rw [hfl, ite_true_eq' _ _ _ (Nat.lt_succ_self m),
        ite_false_eq' _ _ _ (by linarith), ite_false_eq' _ _ _ (not_le.mpr hx')]
    · have hm1_le : m + 1 ≤ Nat.floor (x + 1 / 2) := by
        rw [Nat.le_floor_iff (by linarith)]
        push_cast; linarith
      rw [ite_false_eq' _ _ _ (not_lt.mpr hm1_le)]

private lemma eventuallyEq_nhdsWithin_Iic_of_Iio {f g : ℝ → ℂ} {x : ℝ}
    (hio : f =ᶠ[nhdsWithin x (Set.Iio x)] g) (hat : f x = g x) :
    f =ᶠ[nhdsWithin x (Set.Iic x)] g := by
  rw [← Set.Iio_union_right, nhdsWithin_union]
  exact Filter.eventually_sup.mpr ⟨hio, by simpa [nhdsWithin_singleton] using hat⟩

private lemma eventuallyEq_nhdsWithin_Ici_of_Ioi {f g : ℝ → ℂ} {x : ℝ}
    (hio : f =ᶠ[nhdsWithin x (Set.Ioi x)] g) (hat : f x = g x) :
    f =ᶠ[nhdsWithin x (Set.Ici x)] g := by
  rw [← Set.Ioi_union_left, nhdsWithin_union]
  exact Filter.eventually_sup.mpr ⟨hio, by simpa [nhdsWithin_singleton] using hat⟩

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℂ} {f' : ℂ} {a : ℝ}
    (hL : HasDerivWithinAt f f' (Set.Iic a) a) (hR : HasDerivWithinAt f f' (Set.Ici a) a) :
    HasDerivAt f f' a := by
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
  exact hL.union hR

private lemma continuousAt_of_Iic_Ici {f : ℝ → ℂ} {a : ℝ}
    (hL : ContinuousWithinAt f (Set.Iic a) a) (hR : ContinuousWithinAt f (Set.Ici a) a) :
    ContinuousAt f a := by
  rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici]
  exact hL.union hR

/-- General $C^1$ gluing theorem for `dipolePiecewiseSelect`: if each exterior function
`extFn m` and interior function `intFn j` is $C^1$ and agrees to order $1$ at every
endpoint $j \pm \varepsilon$ ($0 \le j < n$), then the stitched function is everywhere
differentiable with derivative given by `dipolePiecewiseSelect extDeriv intDeriv eps n`,
which is continuous on $\mathbb{R}$. -/
theorem piecewiseSelect_c1_gluing
    (extFn extDeriv intFn intDeriv : ℕ → ℝ → ℂ)
    {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1 / 2) (n : ℕ)
    (hext_d : ∀ m x, HasDerivAt (extFn m) (extDeriv m x) x)
    (hext_c : ∀ m, Continuous (extDeriv m))
    (hint_d : ∀ j x, HasDerivAt (intFn j) (intDeriv j x) x)
    (hint_c : ∀ j, Continuous (intDeriv j))
    (hmatch : ∀ j < n,
      extFn j ((j : ℝ) - eps) = intFn j ((j : ℝ) - eps) ∧
      extDeriv j ((j : ℝ) - eps) = intDeriv j ((j : ℝ) - eps) ∧
      intFn j ((j : ℝ) + eps) = extFn (j + 1) ((j : ℝ) + eps) ∧
      intDeriv j ((j : ℝ) + eps) = extDeriv (j + 1) ((j : ℝ) + eps)) :
    (∀ x : ℝ, HasDerivAt (dipolePiecewiseSelect extFn intFn eps n)
      (dipolePiecewiseSelect extDeriv intDeriv eps n x) x) ∧
    Continuous (dipolePiecewiseSelect extDeriv intDeriv eps n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hy : dipolePiecewiseSelect extFn intFn eps 0 = extFn 0 :=
      funext (dipolePiecewiseSelect_zero extFn intFn eps)
    have hy' : dipolePiecewiseSelect extDeriv intDeriv eps 0 = extDeriv 0 :=
      funext (dipolePiecewiseSelect_zero extDeriv intDeriv eps)
    rw [hy, hy']
    exact ⟨hext_d 0, hext_c 0⟩
  let y := dipolePiecewiseSelect extFn intFn eps n
  let y' := dipolePiecewiseSelect extDeriv intDeriv eps n
  have hpoint : ∀ x : ℝ, HasDerivAt y (y' x) x ∧ ContinuousAt y' x := by
    intro x
    by_cases hlt0 : x < -eps
    · have hev : y =ᶠ[𝓝 x] extFn 0 :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt0) fun _ hs =>
          dipolePiecewiseSelect_of_lt extFn intFn heps0 n hs
      have hev' : y' =ᶠ[𝓝 x] extDeriv 0 :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt0) fun _ hs =>
          dipolePiecewiseSelect_of_lt extDeriv intDeriv heps0 n hs
      dsimp only [y']
      rw [dipolePiecewiseSelect_of_lt extDeriv intDeriv heps0 n hlt0]
      exact ⟨(hext_d 0 x).congr_of_eventuallyEq hev,
        (hext_c 0).continuousAt.congr_of_eventuallyEq hev'⟩
    · by_cases hgtR : (if n = 0 then eps else (n : ℝ) - 1 + eps) < x
      · have hev : y =ᶠ[𝓝 x] extFn n :=
          Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgtR) fun _ hs =>
            dipolePiecewiseSelect_of_right extFn intFn heps0 n hs
        have hev' : y' =ᶠ[𝓝 x] extDeriv n :=
          Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgtR) fun _ hs =>
            dipolePiecewiseSelect_of_right extDeriv intDeriv heps0 n hs
        dsimp only [y']
        rw [dipolePiecewiseSelect_of_right extDeriv intDeriv heps0 n hgtR]
        exact ⟨(hext_d n x).congr_of_eventuallyEq hev,
          (hext_c n).continuousAt.congr_of_eventuallyEq hev'⟩
      · have hx_lo : -eps ≤ x := not_lt.mp hlt0
        have hx_hi : x ≤ (n : ℝ) - 1 + eps := by
          rw [ite_false_eq' _ _ _ (Nat.ne_of_gt hn_pos)] at hgtR
          exact not_lt.mp hgtR
        set j := Nat.floor (x + 1 / 2)
        have hj_lt : j < n := by
          rw [Nat.floor_lt (by linarith)]
          rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos) with ⟨m, rfl⟩
          push_cast at hx_hi ⊢
          linarith
        have hj_le : (j : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
        have hlt_j1 : x + 1 / 2 < (j : ℝ) + 1 := by
          have := Nat.lt_floor_add_one (x + 1 / 2)
          linarith
        have hprev_eq : ∀ f1 f2 : ℕ → ℝ → ℂ, ∀ {s : ℝ},
            (j : ℝ) - 1 + eps < s → s < (j : ℝ) - eps →
            dipolePiecewiseSelect f1 f2 eps n s = f1 j s := by
          intro f1 f2 s hs1 hs2
          cases h_j : j with
          | zero =>
            rw [h_j, Nat.cast_zero, zero_sub] at hs2
            exact dipolePiecewiseSelect_of_lt f1 f2 heps0 n hs2
          | succ m =>
            rw [h_j] at hj_lt hs1 hs2
            have hm_lt : m < n := Nat.lt_of_succ_lt hj_lt
            push_cast at hs1 hs2
            exact dipolePiecewiseSelect_of_gap f1 f2 heps0 hm_lt (by linarith) (by linarith)
        by_cases hleft_end : x = (j : ℝ) - eps
        · rw [hleft_end]
          obtain ⟨hm1, hm2, _, _⟩ := hmatch j hj_lt
          have hL_ev : y =ᶠ[nhdsWithin ((j : ℝ) - eps) (Set.Iio ((j : ℝ) - eps))] extFn j := by
            filter_upwards
              [Ioo_mem_nhdsLT (by linarith : (j : ℝ) - 1 + eps < (j : ℝ) - eps)] with s hs
            exact hprev_eq extFn intFn hs.1 hs.2
          have hL_ev' :
              y' =ᶠ[nhdsWithin ((j : ℝ) - eps) (Set.Iio ((j : ℝ) - eps))] extDeriv j := by
            filter_upwards
              [Ioo_mem_nhdsLT (by linarith : (j : ℝ) - 1 + eps < (j : ℝ) - eps)] with s hs
            exact hprev_eq extDeriv intDeriv hs.1 hs.2
          have hy_at : y ((j : ℝ) - eps) = intFn j ((j : ℝ) - eps) :=
            dipolePiecewiseSelect_of_mem_dipole extFn intFn heps1 hj_lt le_rfl (by linarith)
          have hy'_at : y' ((j : ℝ) - eps) = intDeriv j ((j : ℝ) - eps) :=
            dipolePiecewiseSelect_of_mem_dipole extDeriv intDeriv heps1 hj_lt le_rfl (by linarith)
          have hL_deriv :
              HasDerivWithinAt y (y' ((j : ℝ) - eps))
                (Set.Iic ((j : ℝ) - eps)) ((j : ℝ) - eps) := by
            rw [hy'_at, ← hm2]
            exact hasDerivWithinAt_Iio_iff_Iic.mp
              (((hext_d j ((j : ℝ) - eps)).hasDerivWithinAt
                (s := Set.Iio ((j : ℝ) - eps))).congr_of_eventuallyEq
                hL_ev (hy_at.trans hm1.symm))
          have hR_ev : y =ᶠ[nhdsWithin ((j : ℝ) - eps) (Set.Ioi ((j : ℝ) - eps))] intFn j := by
            filter_upwards
              [Ioo_mem_nhdsGT (by linarith : (j : ℝ) - eps < (j : ℝ) + eps)] with s hs
            exact dipolePiecewiseSelect_of_mem_dipole extFn intFn heps1 hj_lt
              (le_of_lt hs.1) (le_of_lt hs.2)
          have hR_ev' :
              y' =ᶠ[nhdsWithin ((j : ℝ) - eps) (Set.Ioi ((j : ℝ) - eps))] intDeriv j := by
            filter_upwards
              [Ioo_mem_nhdsGT (by linarith : (j : ℝ) - eps < (j : ℝ) + eps)] with s hs
            exact dipolePiecewiseSelect_of_mem_dipole extDeriv intDeriv heps1 hj_lt
              (le_of_lt hs.1) (le_of_lt hs.2)
          have hR_deriv :
              HasDerivWithinAt y (y' ((j : ℝ) - eps))
                (Set.Ici ((j : ℝ) - eps)) ((j : ℝ) - eps) := by
            rw [hy'_at]
            exact hasDerivWithinAt_Ioi_iff_Ici.mp
              (((hint_d j ((j : ℝ) - eps)).hasDerivWithinAt
                (s := Set.Ioi ((j : ℝ) - eps))).congr_of_eventuallyEq hR_ev hy_at)
          have hL_cont :
              ContinuousWithinAt y' (Set.Iic ((j : ℝ) - eps)) ((j : ℝ) - eps) :=
            ((hext_c j).continuousAt.continuousWithinAt).congr_of_eventuallyEq
              (eventuallyEq_nhdsWithin_Iic_of_Iio hL_ev' (hy'_at.trans hm2.symm))
              (hy'_at.trans hm2.symm)
          have hR_cont :
              ContinuousWithinAt y' (Set.Ici ((j : ℝ) - eps)) ((j : ℝ) - eps) :=
            ((hint_c j).continuousAt.continuousWithinAt).congr_of_eventuallyEq
              (eventuallyEq_nhdsWithin_Ici_of_Ioi hR_ev' hy'_at) hy'_at
          exact ⟨hasDerivAt_of_Iic_Ici hL_deriv hR_deriv, continuousAt_of_Iic_Ici hL_cont hR_cont⟩
        · by_cases hright_end : x = (j : ℝ) + eps
          · rw [hright_end]
            obtain ⟨_, _, hp1, hp2⟩ := hmatch j hj_lt
            have hy_at : y ((j : ℝ) + eps) = intFn j ((j : ℝ) + eps) :=
              dipolePiecewiseSelect_of_mem_dipole extFn intFn heps1 hj_lt (by linarith) le_rfl
            have hy'_at : y' ((j : ℝ) + eps) = intDeriv j ((j : ℝ) + eps) :=
              dipolePiecewiseSelect_of_mem_dipole extDeriv intDeriv heps1 hj_lt
                (by linarith) le_rfl
            have hL_ev : y =ᶠ[nhdsWithin ((j : ℝ) + eps) (Set.Iio ((j : ℝ) + eps))] intFn j := by
              filter_upwards
                [Ioo_mem_nhdsLT (by linarith : (j : ℝ) - eps < (j : ℝ) + eps)] with s hs
              exact dipolePiecewiseSelect_of_mem_dipole extFn intFn heps1 hj_lt
                (le_of_lt hs.1) (le_of_lt hs.2)
            have hL_ev' :
                y' =ᶠ[nhdsWithin ((j : ℝ) + eps) (Set.Iio ((j : ℝ) + eps))] intDeriv j := by
              filter_upwards
                [Ioo_mem_nhdsLT (by linarith : (j : ℝ) - eps < (j : ℝ) + eps)] with s hs
              exact dipolePiecewiseSelect_of_mem_dipole extDeriv intDeriv heps1 hj_lt
                (le_of_lt hs.1) (le_of_lt hs.2)
            have hL_deriv :
                HasDerivWithinAt y (y' ((j : ℝ) + eps))
                  (Set.Iic ((j : ℝ) + eps)) ((j : ℝ) + eps) := by
              rw [hy'_at]
              exact hasDerivWithinAt_Iio_iff_Iic.mp
                (((hint_d j ((j : ℝ) + eps)).hasDerivWithinAt
                  (s := Set.Iio ((j : ℝ) + eps))).congr_of_eventuallyEq hL_ev hy_at)
            have hR_ev :
                y =ᶠ[nhdsWithin ((j : ℝ) + eps) (Set.Ioi ((j : ℝ) + eps))] extFn (j + 1) := by
              filter_upwards
                [Ioo_mem_nhdsGT (by linarith : (j : ℝ) + eps < (j : ℝ) + 1 - eps)] with s hs
              exact dipolePiecewiseSelect_of_gap extFn intFn heps0 hj_lt hs.1 hs.2
            have hR_ev' :
                y' =ᶠ[nhdsWithin ((j : ℝ) + eps) (Set.Ioi ((j : ℝ) + eps))] extDeriv (j + 1) := by
              filter_upwards
                [Ioo_mem_nhdsGT (by linarith : (j : ℝ) + eps < (j : ℝ) + 1 - eps)] with s hs
              exact dipolePiecewiseSelect_of_gap extDeriv intDeriv heps0 hj_lt hs.1 hs.2
            have hR_deriv :
                HasDerivWithinAt y (y' ((j : ℝ) + eps))
                  (Set.Ici ((j : ℝ) + eps)) ((j : ℝ) + eps) := by
              rw [hy'_at, hp2]
              exact hasDerivWithinAt_Ioi_iff_Ici.mp
                (((hext_d (j + 1) ((j : ℝ) + eps)).hasDerivWithinAt
                  (s := Set.Ioi ((j : ℝ) + eps))).congr_of_eventuallyEq
                  hR_ev (hy_at.trans hp1))
            have hL_cont :
                ContinuousWithinAt y' (Set.Iic ((j : ℝ) + eps)) ((j : ℝ) + eps) :=
              ((hint_c j).continuousAt.continuousWithinAt).congr_of_eventuallyEq
                (eventuallyEq_nhdsWithin_Iic_of_Iio hL_ev' hy'_at) hy'_at
            have hR_cont :
                ContinuousWithinAt y' (Set.Ici ((j : ℝ) + eps)) ((j : ℝ) + eps) :=
              ((hext_c (j + 1)).continuousAt.continuousWithinAt).congr_of_eventuallyEq
                (eventuallyEq_nhdsWithin_Ici_of_Ioi hR_ev' (hy'_at.trans hp2))
                (hy'_at.trans hp2)
            exact ⟨hasDerivAt_of_Iic_Ici hL_deriv hR_deriv, continuousAt_of_Iic_Ici hL_cont hR_cont⟩
          · by_cases hlt_jm : x < (j : ℝ) - eps
            · have hgt_prev : (j : ℝ) - 1 + eps < x := by linarith
              have hev : y =ᶠ[𝓝 x] extFn j :=
                Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt_prev hlt_jm) fun _ hs =>
                  hprev_eq extFn intFn hs.1 hs.2
              have hev' : y' =ᶠ[𝓝 x] extDeriv j :=
                Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt_prev hlt_jm) fun _ hs =>
                  hprev_eq extDeriv intDeriv hs.1 hs.2
              dsimp only [y']
              rw [hprev_eq extDeriv intDeriv hgt_prev hlt_jm]
              exact ⟨(hext_d j x).congr_of_eventuallyEq hev,
                (hext_c j).continuousAt.congr_of_eventuallyEq hev'⟩
            · by_cases hlt_jp : x < (j : ℝ) + eps
              · have hgt_jm : (j : ℝ) - eps < x :=
                  lt_of_le_of_ne (not_lt.mp hlt_jm) (Ne.symm hleft_end)
                have hev : y =ᶠ[𝓝 x] intFn j :=
                  Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt_jm hlt_jp) fun _ hs =>
                    dipolePiecewiseSelect_of_mem_dipole extFn intFn heps1 hj_lt
                      (le_of_lt hs.1) (le_of_lt hs.2)
                have hev' : y' =ᶠ[𝓝 x] intDeriv j :=
                  Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt_jm hlt_jp) fun _ hs =>
                    dipolePiecewiseSelect_of_mem_dipole extDeriv intDeriv heps1 hj_lt
                      (le_of_lt hs.1) (le_of_lt hs.2)
                dsimp only [y']
                rw [dipolePiecewiseSelect_of_mem_dipole extDeriv intDeriv heps1 hj_lt
                  (le_of_lt hgt_jm) (le_of_lt hlt_jp)]
                exact ⟨(hint_d j x).congr_of_eventuallyEq hev,
                  (hint_c j).continuousAt.congr_of_eventuallyEq hev'⟩
              · have hgt_jp : (j : ℝ) + eps < x :=
                  lt_of_le_of_ne (not_lt.mp hlt_jp) (Ne.symm hright_end)
                have hlt_next : x < (j : ℝ) + 1 - eps := by linarith
                have hev : y =ᶠ[𝓝 x] extFn (j + 1) :=
                  Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt_jp hlt_next) fun _ hs =>
                    dipolePiecewiseSelect_of_gap extFn intFn heps0 hj_lt hs.1 hs.2
                have hev' : y' =ᶠ[𝓝 x] extDeriv (j + 1) :=
                  Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt_jp hlt_next) fun _ hs =>
                    dipolePiecewiseSelect_of_gap extDeriv intDeriv heps0 hj_lt hs.1 hs.2
                dsimp only [y']
                rw [dipolePiecewiseSelect_of_gap extDeriv intDeriv heps0 hj_lt hgt_jp hlt_next]
                exact ⟨(hext_d (j + 1) x).congr_of_eventuallyEq hev,
                  (hext_c (j + 1)).continuousAt.congr_of_eventuallyEq hev'⟩
  refine ⟨fun x => (hpoint x).1, ?_⟩
  rw [continuous_iff_continuousAt]
  exact fun x => (hpoint x).2

end Papers.arxiv_2503_23837
