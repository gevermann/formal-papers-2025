module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christiane Quesne, "Rationally-extended
   radial harmonic oscillator in a position-dependent mass background", arXiv:2512.16510 (v1),
   https://arxiv.org/abs/2512.16510. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16510.PdmExtensions

/-!
# Constant-Mass `α → 0^+` Limits of Rationally-Extended PDM Oscillators (Section 3.2)

Formalizes the constant-mass limit (`α → 0^+`) of the rationally-extended position-dependent mass
(PDM) radial harmonic oscillator from Section 3.2 of Christiane Quesne's *Rationally-extended
radial harmonic oscillator in a position-dependent mass background* (`arXiv:2512.16510v1`):

* Constant-mass virtual-state seed wavefunctions `constMassSeedWave` and seed energies
  `constMassSeedEnergy`, with exact `α → 0^+` convergence (`tendsto_pdmSeedWave_zero`,
  `tendsto_pdmSeedEnergy_zero`, `tendsto_pdmExtEigenvalue_zero`).
* Constant-mass Laguerre denominator polynomials `constMassDenomPoly` / `constMassDenomEval`,
  rational correction potential `constMassRationalPotential`, and `X_m`-Laguerre exceptional
  orthogonal polynomials `constMassXmLaguerrePoly`, with exact `α → 0^+` convergence
  (`tendsto_pdmRationalPotential_zero`, `tendsto_pdmDenomPoly_zero`,
  `tendsto_pdmXmJacobiPoly_zero`).

## Main declarations

* `Papers.arxiv_2512_16510.constMassSeedWave`,
  `Papers.arxiv_2512_16510.constMassSeedEnergy`,
  `Papers.arxiv_2512_16510.constMassRationalPotential`,
  `Papers.arxiv_2512_16510.constMassDenomPoly`,
  `Papers.arxiv_2512_16510.constMassDenomEval`,
  `Papers.arxiv_2512_16510.constMassXmLaguerrePoly`.
* `Papers.arxiv_2512_16510.tendsto_pdmSeedWave_zero`,
  `Papers.arxiv_2512_16510.tendsto_pdmSeedEnergy_zero`,
  `Papers.arxiv_2512_16510.tendsto_pdmExtEigenvalue_zero`,
  `Papers.arxiv_2512_16510.tendsto_pdmRationalPotential_zero`,
  `Papers.arxiv_2512_16510.tendsto_pdmDenomPoly_zero`,
  `Papers.arxiv_2512_16510.tendsto_pdmXmJacobiPoly_zero`.

## Source correspondence

* `RHO-PDM.tex` (`arXiv:2512.16510v1`, Section 3.2):
  - Eq. (3.24) (`constMassSeedWave`, `tendsto_pdmSeedWave_zero`).
  - Eq. (3.25) (`constMassSeedEnergy`, `tendsto_pdmSeedEnergy_zero`).
  - Eq. (3.26) (`constMassRationalPotential`, `tendsto_pdmRationalPotential_zero`).
  - Eq. (3.27) (`constMassDenomPoly`, `constMassDenomEval`, `tendsto_pdmDenomPoly_zero`).
  - Eq. (3.28) (`constMassXmLaguerrePoly`, `tendsto_pdmXmJacobiPoly_zero`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2512_16510

/-- Constant-mass virtual-state seed wavefunction `lim_{α → 0} χ_m^{type}(r; L, ω)`
(Eq. (3.24)). -/
def constMassSeedWave (tp : ExtensionType) (m : ℕ) (L ω r : ℝ) : ℝ :=
  match tp with
  | .typeI =>
      r ^ (L + 1) * Real.exp ((1 / 4 : ℝ) * ω * r ^ 2) *
        (Polynomial.genLaguerre ℝ (L + 1 / 2) m).eval (-(1 / 2 : ℝ) * ω * r ^ 2)
  | .typeII =>
      r ^ (-L) * Real.exp (-(1 / 4 : ℝ) * ω * r ^ 2) *
        (Polynomial.genLaguerre ℝ (-L - 1 / 2) m).eval ((1 / 2 : ℝ) * ω * r ^ 2)
  | .typeIII =>
      r ^ (-L) * Real.exp ((1 / 4 : ℝ) * ω * r ^ 2) *
        (Polynomial.genLaguerre ℝ (-L - 1 / 2) m).eval (-(1 / 2 : ℝ) * ω * r ^ 2)

/-- Definitional formula for `constMassSeedWave`. -/
theorem constMassSeedWave_def (tp : ExtensionType) (m : ℕ) (L ω r : ℝ) :
    constMassSeedWave tp m L ω r =
      match tp with
      | .typeI =>
          r ^ (L + 1) * Real.exp ((1 / 4 : ℝ) * ω * r ^ 2) *
            (Polynomial.genLaguerre ℝ (L + 1 / 2) m).eval (-(1 / 2 : ℝ) * ω * r ^ 2)
      | .typeII =>
          r ^ (-L) * Real.exp (-(1 / 4 : ℝ) * ω * r ^ 2) *
            (Polynomial.genLaguerre ℝ (-L - 1 / 2) m).eval ((1 / 2 : ℝ) * ω * r ^ 2)
      | .typeIII =>
          r ^ (-L) * Real.exp ((1 / 4 : ℝ) * ω * r ^ 2) *
            (Polynomial.genLaguerre ℝ (-L - 1 / 2) m).eval (-(1 / 2 : ℝ) * ω * r ^ 2) := rfl

/-- Constant-mass virtual-state seed energy `lim_{α → 0} ℰ_m^{type}(L, ω)` (Eq. (3.25)). -/
def constMassSeedEnergy (tp : ExtensionType) (m : ℕ) (L ω : ℝ) : ℝ :=
  match tp with
  | .typeI => -ω * (L + 3 / 2 + 2 * (m : ℝ))
  | .typeII => -ω * (L - 1 / 2 - 2 * (m : ℝ))
  | .typeIII => -ω * (-L + 1 / 2 + 2 * (m : ℝ))

/-- Definitional formula for `constMassSeedEnergy`. -/
theorem constMassSeedEnergy_def (tp : ExtensionType) (m : ℕ) (L ω : ℝ) :
    constMassSeedEnergy tp m L ω =
      match tp with
      | .typeI => -ω * (L + 3 / 2 + 2 * (m : ℝ))
      | .typeII => -ω * (L - 1 / 2 - 2 * (m : ℝ))
      | .typeIII => -ω * (-L + 1 / 2 + 2 * (m : ℝ)) := rfl

/-- Constant-mass Laguerre denominator polynomial `L_m^{(γ)}` for the rational extension
(Eq. (3.27)). -/
def constMassDenomPoly (tp : ExtensionType) (m : ℕ) (L : ℝ) : ℝ[X] :=
  match tp with
  | .typeI => Polynomial.genLaguerre ℝ (L - 1 / 2) m
  | .typeII | .typeIII => Polynomial.genLaguerre ℝ (-L - 3 / 2) m

/-- Definitional formula for `constMassDenomPoly`. -/
theorem constMassDenomPoly_def (tp : ExtensionType) (m : ℕ) (L : ℝ) :
    constMassDenomPoly tp m L =
      match tp with
      | .typeI => Polynomial.genLaguerre ℝ (L - 1 / 2) m
      | .typeII | .typeIII => Polynomial.genLaguerre ℝ (-L - 3 / 2) m := rfl

/-- Constant-mass denominator factor `q_m^{(L)}(ρ)` evaluated at `ρ = (1/2) ω r^2`
(Eq. (3.27)). -/
def constMassDenomEval (tp : ExtensionType) (m : ℕ) (L ω r : ℝ) : ℝ :=
  let ρ := (1 / 2 : ℝ) * ω * r ^ 2
  match tp with
  | .typeI => (constMassDenomPoly .typeI m L).eval (-ρ)
  | .typeII => (constMassDenomPoly .typeII m L).eval ρ
  | .typeIII => (constMassDenomPoly .typeIII m L).eval (-ρ)

/-- Definitional formula for `constMassDenomEval`. -/
theorem constMassDenomEval_def (tp : ExtensionType) (m : ℕ) (L ω r : ℝ) :
    constMassDenomEval tp m L ω r =
      let ρ := (1 / 2 : ℝ) * ω * r ^ 2
      match tp with
      | .typeI => (constMassDenomPoly .typeI m L).eval (-ρ)
      | .typeII => (constMassDenomPoly .typeII m L).eval ρ
      | .typeIII => (constMassDenomPoly .typeIII m L).eval (-ρ) := rfl

/-- Constant-mass (`α = 0`) rational correction potential `lim_{α → 0} V_{rat}^{(m)}(r; L, ω)`
in terms of `q_m^{(L)}(ρ)` and its first two `ρ`-derivatives at `ρ = (1/2) ω r^2`
(Eq. (3.26)). -/
def constMassRationalPotential (tp : ExtensionType) (m : ℕ) (L ω r : ℝ) : ℝ :=
  let ρ := (1 / 2 : ℝ) * ω * r ^ 2;
  let q := constMassDenomEval tp m L ω r;
  let dq := match tp with
    | .typeI => -((constMassDenomPoly .typeI m L).derivative.eval (-ρ))
    | .typeII => (constMassDenomPoly .typeII m L).derivative.eval ρ
    | .typeIII => -((constMassDenomPoly .typeIII m L).derivative.eval (-ρ));
  let ddq := match tp with
    | .typeI => (constMassDenomPoly .typeI m L).derivative.derivative.eval (-ρ)
    | .typeII => (constMassDenomPoly .typeII m L).derivative.derivative.eval ρ
    | .typeIII => (constMassDenomPoly .typeIII m L).derivative.derivative.eval (-ρ);
  -2 * ω * (dq / q + 2 * ρ * (ddq / q - (dq / q) ^ 2))

/-- Definitional formula for `constMassRationalPotential`. -/
theorem constMassRationalPotential_def (tp : ExtensionType) (m : ℕ) (L ω r : ℝ) :
    constMassRationalPotential tp m L ω r =
      let ρ := (1 / 2 : ℝ) * ω * r ^ 2;
      let q := constMassDenomEval tp m L ω r;
      let dq := match tp with
        | .typeI => -((constMassDenomPoly .typeI m L).derivative.eval (-ρ))
        | .typeII => (constMassDenomPoly .typeII m L).derivative.eval ρ
        | .typeIII => -((constMassDenomPoly .typeIII m L).derivative.eval (-ρ));
      let ddq := match tp with
        | .typeI => (constMassDenomPoly .typeI m L).derivative.derivative.eval (-ρ)
        | .typeII => (constMassDenomPoly .typeII m L).derivative.derivative.eval ρ
        | .typeIII => (constMassDenomPoly .typeIII m L).derivative.derivative.eval (-ρ);
      -2 * ω * (dq / q + 2 * ρ * (ddq / q - (dq / q) ^ 2)) := rfl

/-- Constant-mass `X_m`-Laguerre polynomial (in `ρ = (1/2) ω r^2`) obtained as the `α → 0^+`
limit of `Q_n^{(m)}(t; L, ω)` (Eq. (3.28)). -/
def constMassXmLaguerrePoly (tp : ExtensionType) (m n : ℕ) (L : ℝ) : ℝ[X] :=
  match tp with
  | .typeI =>
      (constMassDenomPoly .typeI m L).comp (-X) *
          (Polynomial.genLaguerre ℝ (L - 1 / 2) n +
            if n = 0 then 0 else Polynomial.genLaguerre ℝ (L + 1 / 2) (n - 1)) +
        (if m = 0 then 0 else (constMassDenomPoly .typeI (m - 1) (L + 1)).comp (-X)) *
          Polynomial.genLaguerre ℝ (L - 1 / 2) n
  | .typeII =>
      constMassDenomPoly .typeII m L *
          (C (L + 3 / 2) * Polynomial.genLaguerre ℝ (L + 3 / 2) n -
            X * (if n = 0 then 0 else Polynomial.genLaguerre ℝ (L + 5 / 2) (n - 1))) +
        X * (if m = 0 then 0 else constMassDenomPoly .typeII (m - 1) (L - 1)) *
          Polynomial.genLaguerre ℝ (L + 3 / 2) n
  | .typeIII =>
      (constMassDenomPoly .typeIII m L).comp (-X) *
          ((C (L + 3 / 2) - X) * Polynomial.genLaguerre ℝ (L + 3 / 2) n -
            X * (if n = 0 then 0 else Polynomial.genLaguerre ℝ (L + 5 / 2) (n - 1))) -
        X * (if m = 0 then 0 else (constMassDenomPoly .typeIII (m - 1) (L - 1)).comp (-X)) *
          Polynomial.genLaguerre ℝ (L + 3 / 2) n

/-- Definitional formula for `constMassXmLaguerrePoly`. -/
theorem constMassXmLaguerrePoly_def (tp : ExtensionType) (m n : ℕ) (L : ℝ) :
    constMassXmLaguerrePoly tp m n L =
      match tp with
      | .typeI =>
          (constMassDenomPoly .typeI m L).comp (-X) *
              (Polynomial.genLaguerre ℝ (L - 1 / 2) n +
                if n = 0 then 0 else Polynomial.genLaguerre ℝ (L + 1 / 2) (n - 1)) +
            (if m = 0 then 0 else (constMassDenomPoly .typeI (m - 1) (L + 1)).comp (-X)) *
              Polynomial.genLaguerre ℝ (L - 1 / 2) n
      | .typeII =>
          constMassDenomPoly .typeII m L *
              (C (L + 3 / 2) * Polynomial.genLaguerre ℝ (L + 3 / 2) n -
                X * (if n = 0 then 0 else Polynomial.genLaguerre ℝ (L + 5 / 2) (n - 1))) +
            X * (if m = 0 then 0 else constMassDenomPoly .typeII (m - 1) (L - 1)) *
              Polynomial.genLaguerre ℝ (L + 3 / 2) n
      | .typeIII =>
          (constMassDenomPoly .typeIII m L).comp (-X) *
              ((C (L + 3 / 2) - X) * Polynomial.genLaguerre ℝ (L + 3 / 2) n -
                X * (if n = 0 then 0 else Polynomial.genLaguerre ℝ (L + 5 / 2) (n - 1))) -
            X * (if m = 0 then 0 else (constMassDenomPoly .typeIII (m - 1) (L - 1)).comp (-X)) *
              Polynomial.genLaguerre ℝ (L + 3 / 2) n := rfl

private lemma tendsto_ptDelta_zero' {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun α : ℝ ↦ ptDelta α ω) (𝓝[>] 0) (𝓝 ω) := by
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hcont : ContinuousAt (fun α : ℝ ↦ Real.sqrt (ω ^ 2 + α ^ 2)) 0 :=
    Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.add (continuousAt_id.pow 2))
  have hlim : Tendsto (fun α : ℝ ↦ Real.sqrt (ω ^ 2 + α ^ 2)) (𝓝[>] 0)
      (𝓝 (Real.sqrt (ω ^ 2 + 0 ^ 2))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hval : Real.sqrt (ω ^ 2 + 0 ^ 2) = ω := by
    norm_num [Real.sqrt_sq hω.le]
  rw [hval] at hlim
  exact hlim

private lemma tendsto_deformingFn_rpow_const (c r : ℝ) :
    Tendsto (fun α : ℝ ↦ deformingFn α r ^ c) (𝓝[>] 0) (𝓝 1) := by
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hbase : Tendsto (fun α : ℝ ↦ 1 + α * r ^ 2) (𝓝[>] 0) (𝓝 (1 + 0 * r ^ 2)) :=
    tendsto_const_nhds.add (hid.mul_const (r ^ 2))
  simp only [zero_mul, add_zero] at hbase
  have hpow : Tendsto (fun α : ℝ ↦ (1 + α * r ^ 2) ^ c) (𝓝[>] 0) (𝓝 ((1 : ℝ) ^ c)) :=
    hbase.rpow_const (Or.inl one_ne_zero)
  simpa [deformingFn_def, Real.one_rpow] using hpow

private lemma factorial_mul_ringChoose_eq_prod' (x : ℝ) (j : ℕ) :
    (j.factorial : ℝ) * Ring.choose (x + (j : ℝ)) j =
      ∏ i ∈ Finset.range j, (x + 1 + (i : ℝ)) := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hpascal := Ring.choose_succ_succ (x + (k : ℝ)) k
    have hsmul : (((k + 1 : ℕ) : ℝ) * Ring.choose (x + (k : ℝ)) (k + 1)) =
        Ring.choose (x + (k : ℝ)) k * x := by
      have h0 := Ring.choose_smul_choose (x + (k : ℝ)) (Nat.le_succ k)
      have hsub : k.succ - k = 1 := by omega
      rw [Nat.choose_succ_self_right, nsmul_eq_mul, add_sub_cancel_right, hsub,
        Ring.choose_one_right] at h0
      exact h0
    rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ, ← ih,
      Nat.cast_add, Nat.cast_one, ← add_assoc, hpascal, mul_add]
    calc (((k : ℝ) + 1) * (k.factorial : ℝ)) * Ring.choose (x + (k : ℝ)) k +
            (((k : ℝ) + 1) * (k.factorial : ℝ)) * Ring.choose (x + (k : ℝ)) (k + 1)
        = (k.factorial : ℝ) * (((k : ℝ) + 1) * Ring.choose (x + (k : ℝ)) k +
            (((k + 1 : ℕ) : ℝ) * Ring.choose (x + (k : ℝ)) (k + 1))) := by
          push_cast; ring
      _ = (k.factorial : ℝ) * (((k : ℝ) + 1) * Ring.choose (x + (k : ℝ)) k +
            Ring.choose (x + (k : ℝ)) k * x) := by rw [hsmul]
      _ = _ := by ring

private lemma tendsto_range_sum' {ι : Type*} {l : Filter ι} (m : ℕ) {f : ℕ → ι → ℝ} {a : ℕ → ℝ}
    (hf : ∀ j ∈ Finset.range m, Tendsto (f j) l (𝓝 (a j))) :
    Tendsto (fun x ↦ ∑ j ∈ Finset.range m, f j x) l (𝓝 (∑ j ∈ Finset.range m, a j)) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))).add
      (hf k (Finset.mem_range.mpr (Nat.lt_succ_self k)))

private lemma tendsto_range_prod' {ι : Type*} {l : Filter ι} (m : ℕ) {f : ℕ → ι → ℝ} {a : ℕ → ℝ}
    (hf : ∀ j ∈ Finset.range m, Tendsto (f j) l (𝓝 (a j))) :
    Tendsto (fun x ↦ ∏ j ∈ Finset.range m, f j x) l (𝓝 (∏ j ∈ Finset.range m, a j)) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ k ih =>
    simp_rw [Finset.prod_range_succ]
    exact (ih fun j hj ↦ hf j (Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))).mul
      (hf k (Finset.mem_range.mpr (Nat.lt_succ_self k)))

private lemma tendsto_jacobiPoly_shifted_zero (γ s c : ℝ) {ω : ℝ} (hω : 0 < ω) (r : ℝ) (n : ℕ) :
    Tendsto (fun α ↦
        (Polynomial.jacobiPoly ℝ γ (s * (ptDelta α ω / (2 * α)) + c) n).eval
          ((1 - α * r ^ 2) / (1 + α * r ^ 2)))
      (𝓝[>] 0) (𝓝 ((Polynomial.genLaguerre ℝ γ n).eval (s * (1 / 2 : ℝ) * ω * r ^ 2))) := by
  have hD := tendsto_ptDelta_zero' hω
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hterm : ∀ j ∈ Finset.range (n + 1),
      Tendsto (fun α : ℝ ↦
          Ring.choose (γ + (n : ℝ)) (n - j) *
            Ring.choose ((n : ℝ) + γ + (s * (ptDelta α ω / (2 * α)) + c) + (j : ℝ)) j *
            (((1 - α * r ^ 2) / (1 + α * r ^ 2) - 1) / 2) ^ j)
        (𝓝[>] 0)
        (𝓝 ((-1 : ℝ) ^ j * Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ) *
          (s * (1 / 2 : ℝ) * ω * r ^ 2) ^ j)) := by
    intro j _
    have hprod : Tendsto (fun α : ℝ ↦
        ∏ i ∈ Finset.range j,
          (α * ((n : ℝ) + γ + c + 1 + (i : ℝ)) + s * (ptDelta α ω / 2)))
        (𝓝[>] 0) (𝓝 ((s * (ω / 2)) ^ j)) := by
      have hfac : ∀ i ∈ Finset.range j,
          Tendsto (fun α : ℝ ↦
              α * ((n : ℝ) + γ + c + 1 + (i : ℝ)) + s * (ptDelta α ω / 2))
            (𝓝[>] 0) (𝓝 (s * (ω / 2))) := fun i _ ↦ by
        have h1 : Tendsto (fun α : ℝ ↦
              α * ((n : ℝ) + γ + c + 1 + (i : ℝ)) + s * (ptDelta α ω / 2))
            (𝓝[>] 0) (𝓝 (0 * ((n : ℝ) + γ + c + 1 + (i : ℝ)) + s * (ω / 2))) :=
          (hid.mul_const ((n : ℝ) + γ + c + 1 + (i : ℝ))).add
            ((hD.div_const 2).const_mul s)
        simpa using h1
      simpa only [Finset.prod_const, Finset.card_range] using tendsto_range_prod' j hfac
    have hrat : Tendsto (fun α : ℝ ↦ (-r ^ 2 / (1 + α * r ^ 2)) ^ j)
        (𝓝[>] 0) (𝓝 ((-r ^ 2) ^ j)) := by
      have hbase : Tendsto (fun α : ℝ ↦ -r ^ 2 / (1 + α * r ^ 2)) (𝓝[>] 0) (𝓝 (-r ^ 2)) := by
        have h1 : Tendsto (fun α : ℝ ↦ -r ^ 2 / (1 + α * r ^ 2)) (𝓝[>] 0)
            (𝓝 (-r ^ 2 / (1 + 0 * r ^ 2))) :=
          tendsto_const_nhds.div (tendsto_const_nhds.add (hid.mul_const (r ^ 2))) (by norm_num)
        simpa using h1
      exact hbase.pow j
    have hjfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hlim :=
      (hprod.mul hrat).const_mul (Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ))
    have hval : Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ) *
        ((s * (ω / 2)) ^ j * (-r ^ 2) ^ j) =
        (-1 : ℝ) ^ j * Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ) *
          (s * (1 / 2 : ℝ) * ω * r ^ 2) ^ j := by
      rw [neg_pow (r ^ 2) j]
      have hpow : (s * (ω / 2)) ^ j * (r ^ 2) ^ j = (s * (1 / 2 : ℝ) * ω * r ^ 2) ^ j := by
        rw [← mul_pow]; congr 1; ring
      calc (Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ)) *
              ((s * (ω / 2)) ^ j * ((-1 : ℝ) ^ j * (r ^ 2) ^ j))
          = (Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ)) * (-1 : ℝ) ^ j *
              ((s * (ω / 2)) ^ j * (r ^ 2) ^ j) := by ring
        _ = _ := by rw [hpow]; ring
    rw [← hval]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hf : 1 + α * r ^ 2 ≠ 0 := (deformingFn_pos hα r).ne'
    have harg : ((1 - α * r ^ 2) / (1 + α * r ^ 2) - 1) / 2 =
        α * (-r ^ 2 / (1 + α * r ^ 2)) := by field_simp [hf]; ring
    rw [harg, mul_pow, div_mul_eq_mul_div, div_eq_iff hjfac]
    have hpoch :=
      factorial_mul_ringChoose_eq_prod' ((n : ℝ) + γ + (s * (ptDelta α ω / (2 * α)) + c)) j
    have haprod :
        α ^ j * ∏ i ∈ Finset.range j,
            ((n : ℝ) + γ + (s * (ptDelta α ω / (2 * α)) + c) + 1 + (i : ℝ)) =
          ∏ i ∈ Finset.range j,
            (α * ((n : ℝ) + γ + c + 1 + (i : ℝ)) + s * (ptDelta α ω / 2)) := by
      have hpow_prod : α ^ j = ∏ _ ∈ Finset.range j, α := by simp
      rw [hpow_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      field_simp [hα.ne']; ring
    calc Ring.choose (γ + (n : ℝ)) (n - j) *
            ((∏ i ∈ Finset.range j,
                (α * ((n : ℝ) + γ + c + 1 + (i : ℝ)) + s * (ptDelta α ω / 2))) *
              (-r ^ 2 / (1 + α * r ^ 2)) ^ j)
        = Ring.choose (γ + (n : ℝ)) (n - j) * (-r ^ 2 / (1 + α * r ^ 2)) ^ j *
            (∏ i ∈ Finset.range j,
              (α * ((n : ℝ) + γ + c + 1 + (i : ℝ)) + s * (ptDelta α ω / 2))) := by ring
      _ = Ring.choose (γ + (n : ℝ)) (n - j) * (-r ^ 2 / (1 + α * r ^ 2)) ^ j *
            (α ^ j * ∏ i ∈ Finset.range j,
              ((n : ℝ) + γ + (s * (ptDelta α ω / (2 * α)) + c) + 1 + (i : ℝ))) := by
          rw [← haprod]
      _ = Ring.choose (γ + (n : ℝ)) (n - j) * (-r ^ 2 / (1 + α * r ^ 2)) ^ j *
            (α ^ j * ((j.factorial : ℝ) *
              Ring.choose ((n : ℝ) + γ + (s * (ptDelta α ω / (2 * α)) + c) + (j : ℝ)) j)) := by
          rw [hpoch]
      _ = _ := by ring
  have hsum := tendsto_range_sum' (n + 1) hterm
  have hlim_eq :
      (Polynomial.genLaguerre ℝ γ n).eval (s * (1 / 2 : ℝ) * ω * r ^ 2) =
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ) *
            (s * (1 / 2 : ℝ) * ω * r ^ 2) ^ j := by
    rw [Polynomial.genLaguerre_def, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [hlim_eq]
  refine hsum.congr fun α ↦ ?_
  rw [Polynomial.jacobiPoly_eq_sum_sub_one, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  congr 1; ring

/-- **Constant-mass limit of virtual-state seed wavefunctions** (Eq. (3.24)):
`lim_{α → 0^+} χ_m^{type}(r; L, ω) = lim_{α → 0} χ_m^{type}(r; L, ω)` for `ω > 0`. -/
theorem tendsto_pdmSeedWave_zero (tp : ExtensionType) (m : ℕ) (L : ℝ) {ω : ℝ} (hω : 0 < ω)
    (r : ℝ) :
    Tendsto (fun α ↦ pdmSeedWave tp m α L ω r) (𝓝[>] 0) (𝓝 (constMassSeedWave tp m L ω r)) := by
  cases tp with
  | typeI =>
    have henv0 := tendsto_deformingFn_rpow_zero L hω r
    have hinv : Tendsto
        (fun α ↦ (deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))))⁻¹)
        (𝓝[>] 0) (𝓝 (Real.exp ((1 / 4 : ℝ) * ω * r ^ 2))) := by
      have h := henv0.inv₀ (Real.exp_ne_zero _)
      rwa [← Real.exp_neg, show -(-(1 / 4 : ℝ) * ω * r ^ 2) = (1 / 4 : ℝ) * ω * r ^ 2 by ring] at h
    have henv : Tendsto
        (fun α ↦ deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 - ptDelta α ω / (2 * α))))
        (𝓝[>] 0) (𝓝 (Real.exp ((1 / 4 : ℝ) * ω * r ^ 2))) := by
      have hmul := hinv.mul (tendsto_deformingFn_rpow_const (-(L + 5 / 2)) r)
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hf := deformingFn_pos hα r
      rw [← Real.rpow_neg hf.le, ← Real.rpow_add hf]
      congr 1; ring
    have hpoly := tendsto_jacobiPoly_neg_param_zero (L + 1 / 2) hω r m
    simp only [pdmSeedWave_def, constMassSeedWave_def]
    exact (tendsto_const_nhds.mul henv).mul hpoly
  | typeII =>
    have henv : Tendsto
        (fun α ↦ deformingFn α r ^ (-(1 / 2 : ℝ) * (-L + 3 / 2 + ptDelta α ω / (2 * α))))
        (𝓝[>] 0) (𝓝 (Real.exp (-(1 / 4 : ℝ) * ω * r ^ 2))) := by
      simpa [show (-L - 1) + 5 / 2 = -L + 3 / 2 by ring] using
        tendsto_deformingFn_rpow_zero (-L - 1) hω r
    have hpoly := tendsto_jacobiPoly_pos_param_zero (-L - 1 / 2) hω r m
    simp only [pdmSeedWave_def, constMassSeedWave_def]
    exact (tendsto_const_nhds.mul henv).mul hpoly
  | typeIII =>
    have henv0 := tendsto_deformingFn_rpow_zero (-L - 1) hω r
    have hinv : Tendsto
        (fun α ↦ (deformingFn α r ^
          (-(1 / 2 : ℝ) * ((-L - 1) + 5 / 2 + ptDelta α ω / (2 * α))))⁻¹)
        (𝓝[>] 0) (𝓝 (Real.exp ((1 / 4 : ℝ) * ω * r ^ 2))) := by
      have h := henv0.inv₀ (Real.exp_ne_zero _)
      rwa [← Real.exp_neg, show -(-(1 / 4 : ℝ) * ω * r ^ 2) = (1 / 4 : ℝ) * ω * r ^ 2 by ring] at h
    have henv : Tendsto
        (fun α ↦ deformingFn α r ^ (-(1 / 2 : ℝ) * (-L + 3 / 2 - ptDelta α ω / (2 * α))))
        (𝓝[>] 0) (𝓝 (Real.exp ((1 / 4 : ℝ) * ω * r ^ 2))) := by
      have hmul := hinv.mul (tendsto_deformingFn_rpow_const (-(-L + 3 / 2)) r)
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hf := deformingFn_pos hα r
      rw [← Real.rpow_neg hf.le, ← Real.rpow_add hf]
      congr 1; ring
    have hpoly := tendsto_jacobiPoly_neg_param_zero (-L - 1 / 2) hω r m
    simp only [pdmSeedWave_def, constMassSeedWave_def]
    exact (tendsto_const_nhds.mul henv).mul hpoly

/-- **Constant-mass limit of virtual-state seed energies** (Eq. (3.25)):
`lim_{α → 0} ℰ_m^{type}(L, ω) = lim_{α → 0} ℰ_m^{type}(L, ω)`. -/
theorem tendsto_pdmSeedEnergy_zero (tp : ExtensionType) (m : ℕ) (L : ℝ) {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun α ↦ pdmSeedEnergy tp m α L ω) (𝓝[>] 0)
      (𝓝 (constMassSeedEnergy tp m L ω)) := by
  have hD := tendsto_ptDelta_zero' hω
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  cases tp with
  | typeI =>
    simp only [pdmSeedEnergy_def, constMassSeedEnergy_def]
    have h1 := (((hid.mul_const (2 * L + 5 / 2)).sub (hD.const_mul (L + 3 / 2))).add
      (((hid.mul_const (L + 3 / 2)).sub (hD.div_const 2)).const_mul 4 |>.mul_const (m : ℝ))).add
      ((hid.const_mul 4).mul_const ((m : ℝ) ^ 2))
    convert h1 using 2; ring
  | typeII =>
    simp only [pdmSeedEnergy_def, constMassSeedEnergy_def]
    have h1 := (((hid.mul_const (-2 * L + 1 / 2)).sub (hD.const_mul (L - 1 / 2))).add
      (((hid.mul_const (-L + 1 / 2)).add (hD.div_const 2)).const_mul 4 |>.mul_const (m : ℝ))).add
      ((hid.const_mul 4).mul_const ((m : ℝ) ^ 2))
    convert h1 using 2; ring
  | typeIII =>
    simp only [pdmSeedEnergy_def, constMassSeedEnergy_def]
    have h1 := (((hid.mul_const (-2 * L + 1 / 2)).add (hD.const_mul (L - 1 / 2))).add
      (((hid.mul_const (-L + 1 / 2)).sub (hD.div_const 2)).const_mul 4 |>.mul_const (m : ℝ))).add
      ((hid.const_mul 4).mul_const ((m : ℝ) ^ 2))
    convert h1 using 2; ring

/-- **Constant-mass limit of extended PDM oscillator eigenvalues** (Eqs. (3.18)–(3.19)):
for `ω > 0`, `E_n^{(ext)}(L, ω)` converges as `α → 0^+` to `E_n^{(0)}(L, ω)` (Types I and II)
and to `ω (L + 7/2 + 2n)` (Type III). -/
theorem tendsto_pdmExtEigenvalue_zero (tp : ExtensionType) (L : ℝ) {ω : ℝ} (hω : 0 < ω) (n : ℕ) :
    Tendsto (fun α ↦ pdmExtEigenvalue tp α L ω n) (𝓝[>] 0)
      (𝓝 (match tp with
        | .typeI | .typeII => constMassEigenvalue L ω n
        | .typeIII => ω * (L + 7 / 2 + 2 * (n : ℝ)))) := by
  have hD := tendsto_ptDelta_zero' hω
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  cases tp with
  | typeI | typeII =>
    simp only [pdmExtEigenvalue_def, constMassEigenvalue_def]
    have h1 := (((hid.mul_const (2 * L + 5 / 2)).add (hD.const_mul (L + 3 / 2))).add
      (((hid.mul_const (L + 3 / 2)).add (hD.div_const 2)).const_mul 4 |>.mul_const (n : ℝ))).add
      ((hid.const_mul 4).mul_const ((n : ℝ) ^ 2))
    convert h1 using 2; ring
  | typeIII =>
    simp only [pdmExtEigenvalue_def]
    have h1 := (((hid.mul_const (6 * L + 25 / 2)).add (hD.const_mul (L + 7 / 2))).add
      (((hid.mul_const (L + 7 / 2)).add (hD.div_const 2)).const_mul 4 |>.mul_const (n : ℝ))).add
      ((hid.const_mul 4).mul_const ((n : ℝ) ^ 2))
    convert h1 using 2; ring

/-- **Jacobi-to-Laguerre denominator limit** (Eq. (3.27)):
`lim_{α → 0^+} p_m^{(L, Δ)}((1 - α r^2)/(1 + α r^2)) = q_m^{(L)}((1/2) ω r^2)`. -/
theorem tendsto_pdmDenomPoly_zero (tp : ExtensionType) (m : ℕ) (L : ℝ) {ω : ℝ} (hω : 0 < ω)
    (r : ℝ) :
    Tendsto (fun α ↦ (pdmDenomPoly tp m α L ω).eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)))
      (𝓝[>] 0) (𝓝 (constMassDenomEval tp m L ω r)) := by
  cases tp with
  | typeI =>
    have h := tendsto_jacobiPoly_shifted_zero (L - 1 / 2) (-1) (-1) hω r m
    simp only [pdmDenomPoly_def, ptDenomPoly_def, ptParamA_def, ptParamB_def,
      constMassDenomEval_def, constMassDenomPoly_def]
    convert h using 3 <;> ring
  | typeII =>
    have h := tendsto_jacobiPoly_shifted_zero (-L - 3 / 2) 1 (-1) hω r m
    simp only [pdmDenomPoly_def, ptDenomPoly_def, ptParamA_def, ptParamB_def,
      constMassDenomEval_def, constMassDenomPoly_def]
    convert h using 3 <;> ring
  | typeIII =>
    have h := tendsto_jacobiPoly_shifted_zero (-L - 3 / 2) (-1) (-1) hω r m
    simp only [pdmDenomPoly_def, ptDenomPoly_def, ptParamA_def, ptParamB_def,
      constMassDenomEval_def, constMassDenomPoly_def]
    convert h using 3 <;> ring

private lemma tendsto_one_div_deformingFn (r : ℝ) :
    Tendsto (fun α : ℝ ↦ 1 / deformingFn α r) (𝓝[>] 0) (𝓝 1) := by
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun α : ℝ ↦ 1 / (1 + α * r ^ 2)) (𝓝[>] 0) (𝓝 (1 / (1 + 0 * r ^ 2))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (hid.mul_const (r ^ 2))) (by norm_num)
  simpa [deformingFn_def] using h1

private lemma tendsto_alpha_mul_pdmDenomPoly_deriv_zero (tp : ExtensionType) (m : ℕ) (L : ℝ)
    {ω : ℝ} (hω : 0 < ω) (r : ℝ) :
    Tendsto (fun α ↦ α * (pdmDenomPoly tp m α L ω).derivative.eval
        ((1 - α * r ^ 2) / (1 + α * r ^ 2)))
      (𝓝[>] 0)
      (𝓝 (-(ω / 4) *
        let ρ := (1 / 2 : ℝ) * ω * r ^ 2
        match tp with
        | .typeI => -((constMassDenomPoly .typeI m L).derivative.eval (-ρ))
        | .typeII => (constMassDenomPoly .typeII m L).derivative.eval ρ
        | .typeIII => -((constMassDenomPoly .typeIII m L).derivative.eval (-ρ)))) := by
  have hD := tendsto_ptDelta_zero' hω
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  cases m with
  | zero =>
    cases tp <;>
      simp [pdmDenomPoly_def, ptDenomPoly_def, constMassDenomPoly_def, Polynomial.jacobiPoly_zero,
        Polynomial.genLaguerre_zero]
  | succ k =>
    cases tp with
    | typeI =>
      have hP := tendsto_jacobiPoly_shifted_zero (L + 1 / 2) (-1) 0 hω r k
      have hc :
          Tendsto (fun α : ℝ ↦ α * (((k + 1 : ℕ) : ℝ) + ptParamA L - ptParamB α ω - 1) / 2)
            (𝓝[>] 0) (𝓝 (-(ω / 4))) := by
        have h1 :=
          ((hid.mul_const (((k + 1 : ℕ) : ℝ) + L - 1 / 2)).sub (hD.div_const 2)).div_const 2
        rw [zero_mul, zero_sub] at h1
        refine (h1.congr' ?_).trans_eq (by ring_nf)
        filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        simp only [ptParamA_def, ptParamB_def]; field_simp [hα.ne']; ring_nf
      have hm := hc.mul hP
      simp only [pdmDenomPoly_def, ptDenomPoly_def, derivative_jacobiPoly, Nat.succ_ne_zero,
        ↓reduceIte, Nat.add_sub_cancel, constMassDenomPoly_def,
        Polynomial.derivative_genLaguerre_succ, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_neg, neg_neg] at hm ⊢
      refine (hm.congr' ?_).trans_eq (by ring_nf)
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      simp only [ptParamA_def, ptParamB_def]; field_simp [hα.ne']; ring_nf
    | typeII =>
      have hP := tendsto_jacobiPoly_shifted_zero (-L - 1 / 2) 1 0 hω r k
      have hc :
          Tendsto (fun α : ℝ ↦ α * (((k + 1 : ℕ) : ℝ) - ptParamA L + ptParamB α ω - 1) / 2)
            (𝓝[>] 0) (𝓝 (ω / 4)) := by
        have h1 :=
          ((hid.mul_const (((k + 1 : ℕ) : ℝ) - L - 3 / 2)).add (hD.div_const 2)).div_const 2
        rw [zero_mul, zero_add] at h1
        refine (h1.congr' ?_).trans_eq (by ring_nf)
        filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        simp only [ptParamA_def, ptParamB_def]; field_simp [hα.ne']; ring_nf
      have hm := hc.mul hP
      simp only [pdmDenomPoly_def, ptDenomPoly_def, derivative_jacobiPoly, Nat.succ_ne_zero,
        ↓reduceIte, Nat.add_sub_cancel, constMassDenomPoly_def,
        Polynomial.derivative_genLaguerre_succ, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_neg] at hm ⊢
      refine (hm.congr' ?_).trans_eq (by ring_nf)
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      simp only [ptParamA_def, ptParamB_def]; field_simp [hα.ne']; ring_nf
    | typeIII =>
      have hP := tendsto_jacobiPoly_shifted_zero (-L - 1 / 2) (-1) 0 hω r k
      have hc :
          Tendsto (fun α : ℝ ↦ α * (((k + 1 : ℕ) : ℝ) - ptParamA L - ptParamB α ω) / 2)
            (𝓝[>] 0) (𝓝 (-(ω / 4))) := by
        have h1 :=
          ((hid.mul_const (((k + 1 : ℕ) : ℝ) - L - 3 / 2)).sub (hD.div_const 2)).div_const 2
        rw [zero_mul, zero_sub] at h1
        refine (h1.congr' ?_).trans_eq (by ring_nf)
        filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        simp only [ptParamA_def, ptParamB_def]; field_simp [hα.ne']; ring_nf
      have hm := hc.mul hP
      simp only [pdmDenomPoly_def, ptDenomPoly_def, derivative_jacobiPoly, Nat.succ_ne_zero,
        ↓reduceIte, Nat.add_sub_cancel, constMassDenomPoly_def,
        Polynomial.derivative_genLaguerre_succ, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_neg, neg_neg] at hm ⊢
      refine (hm.congr' ?_).trans_eq (by ring_nf)
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      simp only [ptParamA_def, ptParamB_def]; field_simp [hα.ne']; ring_nf

private lemma tendsto_alpha_sq_mul_pdmDenomPoly_deriv2_zero (tp : ExtensionType) (m : ℕ) (L : ℝ)
    {ω : ℝ} (hω : 0 < ω) (r : ℝ) :
    Tendsto (fun α ↦ α ^ 2 * (pdmDenomPoly tp m α L ω).derivative.derivative.eval
        ((1 - α * r ^ 2) / (1 + α * r ^ 2)))
      (𝓝[>] 0)
      (𝓝 ((ω ^ 2 / 16) *
        let ρ := (1 / 2 : ℝ) * ω * r ^ 2
        match tp with
        | .typeI => (constMassDenomPoly .typeI m L).derivative.derivative.eval (-ρ)
        | .typeII => (constMassDenomPoly .typeII m L).derivative.derivative.eval ρ
        | .typeIII => (constMassDenomPoly .typeIII m L).derivative.derivative.eval (-ρ))) := by
  have hD := tendsto_ptDelta_zero' hω
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  rcases m with _ | _ | k
  · cases tp <;>
      simp [pdmDenomPoly_def, ptDenomPoly_def, constMassDenomPoly_def, Polynomial.jacobiPoly_zero,
        Polynomial.genLaguerre_zero]
  · cases tp <;>
      simp [pdmDenomPoly_def, ptDenomPoly_def, constMassDenomPoly_def, Polynomial.jacobiPoly_one,
        Polynomial.derivative_genLaguerre_succ, Polynomial.genLaguerre_zero]
  · cases tp with
    | typeI =>
      have hP := tendsto_jacobiPoly_shifted_zero (L + 3 / 2) (-1) 1 hω r k
      have hc1 :
          Tendsto (fun α : ℝ ↦ α * (((k + 2 : ℕ) : ℝ) + ptParamA L - ptParamB α ω - 1) / 2)
            (𝓝[>] 0) (𝓝 (-(ω / 4))) := by
        have h1 :=
          ((hid.mul_const (((k + 2 : ℕ) : ℝ) + L - 1 / 2)).sub (hD.div_const 2)).div_const 2
        rw [zero_mul, zero_sub] at h1
        refine (h1.congr' ?_).trans_eq (by ring_nf)
        filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        simp only [ptParamA_def, ptParamB_def]; field_simp [hα.ne']; ring_nf
      have hc2 :
          Tendsto (fun α : ℝ ↦ α * (((k + 1 : ℕ) : ℝ) + ptParamA L - ptParamB α ω + 1) / 2)
            (𝓝[>] 0) (𝓝 (-(ω / 4))) := by
        have h1 :=
          ((hid.mul_const (((k + 1 : ℕ) : ℝ) + L + 3 / 2)).sub (hD.div_const 2)).div_const 2
        rw [zero_mul, zero_sub] at h1
        refine (h1.congr' ?_).trans_eq (by ring_nf)
        filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        simp only [ptParamA_def, ptParamB_def]; field_simp [hα.ne']; ring_nf
      have hm := (hc1.mul hc2).mul hP
      simp only [pdmDenomPoly_def, ptDenomPoly_def, derivative_jacobiPoly,
        Polynomial.derivative_C_mul, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        constMassDenomPoly_def, Polynomial.derivative_genLaguerre_succ, Polynomial.derivative_neg,
        Polynomial.eval_mul, Polynomial.eval_C, neg_neg] at hm ⊢
      refine (hm.congr' ?_).trans_eq (by ring_nf)
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      simp only [ptParamA_def, ptParamB_def]; field_simp [hα.ne']; ring_nf
    | typeII =>
      have hP := tendsto_jacobiPoly_shifted_zero (-L + 1 / 2) 1 1 hω r k
      have hc1 :
          Tendsto (fun α : ℝ ↦ α * (((k + 2 : ℕ) : ℝ) - ptParamA L + ptParamB α ω - 1) / 2)
            (𝓝[>] 0) (𝓝 (ω / 4)) := by
        have h1 :=
          ((hid.mul_const (((k + 2 : ℕ) : ℝ) - L - 3 / 2)).add (hD.div_const 2)).div_const 2
        rw [zero_mul, zero_add] at h1
        refine (h1.congr' ?_).trans_eq (by ring_nf)
        filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        simp only [ptParamA_def, ptParamB_def]; field_simp [hα.ne']; ring_nf
      have hc2 :
          Tendsto (fun α : ℝ ↦ α * (((k + 1 : ℕ) : ℝ) - ptParamA L + ptParamB α ω + 1) / 2)
            (𝓝[>] 0) (𝓝 (ω / 4)) := by
        have h1 :=
          ((hid.mul_const (((k + 1 : ℕ) : ℝ) - L + 1 / 2)).add (hD.div_const 2)).div_const 2
        rw [zero_mul, zero_add] at h1
        refine (h1.congr' ?_).trans_eq (by ring_nf)
        filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        simp only [ptParamA_def, ptParamB_def]; field_simp [hα.ne']; ring_nf
      have hm := (hc1.mul hc2).mul hP
      simp only [pdmDenomPoly_def, ptDenomPoly_def, derivative_jacobiPoly,
        Polynomial.derivative_C_mul, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        constMassDenomPoly_def, Polynomial.derivative_genLaguerre_succ, Polynomial.derivative_neg,
        Polynomial.eval_mul, Polynomial.eval_C, neg_neg] at hm ⊢
      refine (hm.congr' ?_).trans_eq (by ring_nf)
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      simp only [ptParamA_def, ptParamB_def]; field_simp [hα.ne']; ring_nf
    | typeIII =>
      have hP := tendsto_jacobiPoly_shifted_zero (-L + 1 / 2) (-1) 1 hω r k
      have hc1 :
          Tendsto (fun α : ℝ ↦ α * (((k + 2 : ℕ) : ℝ) - ptParamA L - ptParamB α ω) / 2)
            (𝓝[>] 0) (𝓝 (-(ω / 4))) := by
        have h1 :=
          ((hid.mul_const (((k + 2 : ℕ) : ℝ) - L - 3 / 2)).sub (hD.div_const 2)).div_const 2
        rw [zero_mul, zero_sub] at h1
        refine (h1.congr' ?_).trans_eq (by ring_nf)
        filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        simp only [ptParamA_def, ptParamB_def]; field_simp [hα.ne']; ring_nf
      have hc2 :
          Tendsto (fun α : ℝ ↦ α * (((k + 1 : ℕ) : ℝ) - ptParamA L - ptParamB α ω + 2) / 2)
            (𝓝[>] 0) (𝓝 (-(ω / 4))) := by
        have h1 :=
          ((hid.mul_const (((k + 1 : ℕ) : ℝ) - L + 1 / 2)).sub (hD.div_const 2)).div_const 2
        rw [zero_mul, zero_sub] at h1
        refine (h1.congr' ?_).trans_eq (by ring_nf)
        filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        simp only [ptParamA_def, ptParamB_def]; field_simp [hα.ne']; ring_nf
      have hm := (hc1.mul hc2).mul hP
      simp only [pdmDenomPoly_def, ptDenomPoly_def, derivative_jacobiPoly,
        Polynomial.derivative_C_mul, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        constMassDenomPoly_def, Polynomial.derivative_genLaguerre_succ, Polynomial.derivative_neg,
        Polynomial.eval_mul, Polynomial.eval_C, neg_neg] at hm ⊢
      refine (hm.congr' ?_).trans_eq (by ring_nf)
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      simp only [ptParamA_def, ptParamB_def]; field_simp [hα.ne']; ring_nf

/-- **Constant-mass limit of the rational correction potential** (Eq. (3.26)):
for `ω > 0` and away from zeros of `q_m^{(L)}((1/2) ω r^2)`,
`lim_{α → 0^+} V_{rat}^{(m)}(r; L, ω) = constMassRationalPotential tp m L ω r`. -/
theorem tendsto_pdmRationalPotential_zero (tp : ExtensionType) (m : ℕ) (L : ℝ)
    {ω : ℝ} (hω : 0 < ω) (r : ℝ) (hq : constMassDenomEval tp m L ω r ≠ 0) :
    Tendsto (fun α ↦ pdmRationalPotential tp m α L ω r) (𝓝[>] 0)
      (𝓝 (constMassRationalPotential tp m L ω r)) := by
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hf1 := tendsto_one_div_deformingFn r
  have hp := tendsto_pdmDenomPoly_zero tp m L hω r
  have hdp := tendsto_alpha_mul_pdmDenomPoly_deriv_zero tp m L hω r
  have hddp := tendsto_alpha_sq_mul_pdmDenomPoly_deriv2_zero tp m L hω r
  have ht : Tendsto (fun α : ℝ ↦ (1 - α * r ^ 2) / (1 + α * r ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have hnum : Tendsto (fun α : ℝ ↦ 1 - α * r ^ 2) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hid.mul_const (r ^ 2))
    have h := hnum.mul hf1
    rw [mul_one] at h
    exact h.congr fun α ↦ by simp [deformingFn_def, div_eq_mul_inv]
  have hq1 := hdp.div hp hq
  have hq2 := hddp.div hp hq
  have htot :=
    ((ht.mul hq1).const_mul 8).sub
      (((hf1.pow 2).const_mul (32 * r ^ 2)).mul (hq2.sub (hq1.pow 2)))
  convert htot.congr' ?_ using 2
  · cases tp <;> simp only [constMassRationalPotential_def] <;> ring_nf
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hf : 1 + α * r ^ 2 ≠ 0 := (deformingFn_pos hα r).ne'
    simp only [Pi.div_apply, pdmRationalPotential_def, deformingFn_def]
    field_simp [hα.ne', hf]; ring

/-- **`X_m`-Jacobi to `X_m`-Laguerre convergence** (Eq. (3.28)):
under the type-dependent scaling (`2 α / ω` for Type I, `-1` for Type II, `-1 / 2` for Type III),
`Q_n^{(m)}(t; L, ω)` converges as `α → 0^+` to the constant-mass `X_m`-Laguerre EOP evaluated at
`ρ = (1/2) ω r^2`. -/
theorem tendsto_pdmXmJacobiPoly_zero (tp : ExtensionType) (m n : ℕ) (L : ℝ)
    {ω : ℝ} (hω : 0 < ω) (r : ℝ) :
    Tendsto (fun α ↦
        (match tp with
          | .typeI => 2 * α / ω
          | .typeII => -1
          | .typeIII => -(1 / 2 : ℝ)) *
          (pdmXmJacobiPoly tp m n α L ω).eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)))
      (𝓝[>] 0) (𝓝 ((constMassXmLaguerrePoly tp m n L).eval ((1 / 2 : ℝ) * ω * r ^ 2))) := by
  have hD := tendsto_ptDelta_zero' hω
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hf1 := tendsto_one_div_deformingFn r
  cases tp with
  | typeI =>
    have hp_m := tendsto_pdmDenomPoly_zero .typeI m L hω r
    have hp_m1 : Tendsto (fun α ↦
        (if m = 0 then 0 else ptDenomPoly .typeI (m - 1) (ptParamA L + 1) (ptParamB α ω - 1)).eval
          ((1 - α * r ^ 2) / (1 + α * r ^ 2)))
        (𝓝[>] 0)
        (𝓝 ((if m = 0 then 0 else
          (constMassDenomPoly .typeI (m - 1) (L + 1)).comp (-X)).eval
          ((1 / 2 : ℝ) * ω * r ^ 2))) := by
      cases m with
      | zero => simp
      | succ k =>
        have h := tendsto_jacobiPoly_shifted_zero (L + 1 / 2) (-1) 0 hω r k
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.eval_comp,
          Polynomial.eval_neg, Polynomial.eval_X, constMassDenomPoly_def, ptDenomPoly_def,
          ptParamA_def, ptParamB_def] at h ⊢
        convert h using 3 <;> ring_nf
    have hP_n : Tendsto (fun α ↦
        (Polynomial.jacobiPoly ℝ (ptParamA L - 3 / 2) (ptParamB α ω + 1 / 2) n).eval
          ((1 - α * r ^ 2) / (1 + α * r ^ 2)))
        (𝓝[>] 0) (𝓝 ((Polynomial.genLaguerre ℝ (L - 1 / 2) n).eval ((1 / 2 : ℝ) * ω * r ^ 2))) := by
      have h := tendsto_jacobiPoly_shifted_zero (L - 1 / 2) 1 1 hω r n
      simp only [ptParamA_def, ptParamB_def] at h ⊢
      convert h using 3 <;> ring_nf
    have hP_n1 : Tendsto (fun α ↦
        (if n = 0 then 0 else
          Polynomial.jacobiPoly ℝ (ptParamA L - 1 / 2) (ptParamB α ω + 3 / 2) (n - 1)).eval
          ((1 - α * r ^ 2) / (1 + α * r ^ 2)))
        (𝓝[>] 0)
        (𝓝 ((if n = 0 then 0 else Polynomial.genLaguerre ℝ (L + 1 / 2) (n - 1)).eval
          ((1 / 2 : ℝ) * ω * r ^ 2))) := by
      cases n with
      | zero => simp
      | succ k =>
        have h := tendsto_jacobiPoly_shifted_zero (L + 1 / 2) 1 2 hω r k
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ptParamA_def, ptParamB_def]
        convert h using 3 <;> ring_nf
    have hc1 : Tendsto (fun α : ℝ ↦ (2 * α + ptDelta α ω) / ω) (𝓝[>] 0) (𝓝 1) := by
      have h := ((hid.const_mul 2).add hD).div_const ω
      rwa [mul_zero, zero_add, div_self hω.ne'] at h
    have hc2 : Tendsto (fun α : ℝ ↦
        (1 / deformingFn α r) * ((2 * α * ((n : ℝ) + L + 3 / 2) + ptDelta α ω) / ω))
        (𝓝[>] 0) (𝓝 1) := by
      have h2 := ((hid.mul_const (2 * ((n : ℝ) + L + 3 / 2))).add hD).div_const ω
      rw [zero_mul, zero_add, div_self hω.ne'] at h2
      have hm := hf1.mul h2
      rw [show (1 : ℝ) * 1 = 1 by ring] at hm
      exact hm.congr fun α ↦ by ring
    have hc3 : Tendsto (fun α : ℝ ↦
        (1 / deformingFn α r) * ((2 * α * ((m : ℝ) + L - 1 / 2) - ptDelta α ω) / ω))
        (𝓝[>] 0) (𝓝 (-1)) := by
      have h2 := ((hid.mul_const (2 * ((m : ℝ) + L - 1 / 2))).sub hD).div_const ω
      rw [zero_mul, zero_sub, neg_div, div_self hω.ne'] at h2
      have hm := hf1.mul h2
      rw [show (1 : ℝ) * (-1) = -1 by ring] at hm
      exact hm.congr fun α ↦ by ring
    simp only [pdmDenomPoly_def] at hp_m
    have htot :=
      ((hc1.mul hp_m).mul hP_n).add (((hc2.mul hp_m).mul hP_n1).sub ((hc3.mul hp_m1).mul hP_n))
    simp only [constMassXmLaguerrePoly_def, constMassDenomEval_def, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X] at htot ⊢
    convert htot.congr' ?_ using 2
    · ring
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hf : 1 + α * r ^ 2 ≠ 0 := (deformingFn_pos hα r).ne'
      simp only [pdmXmJacobiPoly_def, xmJacobiPoly_def, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
        Polynomial.eval_X, ptParamA_def, ptParamB_def, deformingFn_def]
      field_simp [hα.ne', hω.ne', hf]; ring
  | typeII =>
    have hp_m := tendsto_pdmDenomPoly_zero .typeII m L hω r
    have hp_m1 : Tendsto (fun α ↦
        (if m = 0 then 0 else ptDenomPoly .typeII (m - 1) (ptParamA L - 1) (ptParamB α ω + 1)).eval
          ((1 - α * r ^ 2) / (1 + α * r ^ 2)))
        (𝓝[>] 0)
        (𝓝 ((if m = 0 then 0 else constMassDenomPoly .typeII (m - 1) (L - 1)).eval
          ((1 / 2 : ℝ) * ω * r ^ 2))) := by
      cases m with
      | zero => simp
      | succ k =>
        have h := tendsto_jacobiPoly_shifted_zero (-L - 1 / 2) 1 0 hω r k
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, constMassDenomPoly_def,
          ptDenomPoly_def, ptParamA_def, ptParamB_def] at h ⊢
        convert h using 3 <;> ring_nf
    have hP_n : Tendsto (fun α ↦
        (Polynomial.jacobiPoly ℝ (ptParamA L + 1 / 2) (ptParamB α ω - 3 / 2) n).eval
          ((1 - α * r ^ 2) / (1 + α * r ^ 2)))
        (𝓝[>] 0) (𝓝 ((Polynomial.genLaguerre ℝ (L + 3 / 2) n).eval ((1 / 2 : ℝ) * ω * r ^ 2))) := by
      have h := tendsto_jacobiPoly_shifted_zero (L + 3 / 2) 1 (-1) hω r n
      simp only [ptParamA_def, ptParamB_def] at h ⊢
      convert h using 3 <;> ring_nf
    have hP_n1 : Tendsto (fun α ↦
        (if n = 0 then 0 else
          Polynomial.jacobiPoly ℝ (ptParamA L + 3 / 2) (ptParamB α ω - 1 / 2) (n - 1)).eval
          ((1 - α * r ^ 2) / (1 + α * r ^ 2)))
        (𝓝[>] 0)
        (𝓝 ((if n = 0 then 0 else Polynomial.genLaguerre ℝ (L + 5 / 2) (n - 1)).eval
          ((1 / 2 : ℝ) * ω * r ^ 2))) := by
      cases n with
      | zero => simp
      | succ k =>
        have h := tendsto_jacobiPoly_shifted_zero (L + 5 / 2) 1 0 hω r k
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ptParamA_def, ptParamB_def]
        convert h using 3 <;> ring_nf
    have hc2 : Tendsto (fun α : ℝ ↦
        (r ^ 2 / deformingFn α r) * (α * ((n : ℝ) + L + 3 / 2) + ptDelta α ω / 2))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * ω * r ^ 2)) := by
      have h2 := (hid.mul_const ((n : ℝ) + L + 3 / 2)).add (hD.div_const 2)
      rw [zero_mul, zero_add] at h2
      have hm := (hf1.const_mul (r ^ 2)).mul h2
      rw [show r ^ 2 * 1 * (ω / 2) = (1 / 2 : ℝ) * ω * r ^ 2 by ring] at hm
      exact hm.congr fun α ↦ by ring
    have hc3 : Tendsto (fun α : ℝ ↦
        (r ^ 2 / deformingFn α r) * (α * ((m : ℝ) - L - 3 / 2) + ptDelta α ω / 2))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * ω * r ^ 2)) := by
      have h2 := (hid.mul_const ((m : ℝ) - L - 3 / 2)).add (hD.div_const 2)
      rw [zero_mul, zero_add] at h2
      have hm := (hf1.const_mul (r ^ 2)).mul h2
      rw [show r ^ 2 * 1 * (ω / 2) = (1 / 2 : ℝ) * ω * r ^ 2 by ring] at hm
      exact hm.congr fun α ↦ by ring
    simp only [pdmDenomPoly_def] at hp_m
    have htot :=
      ((tendsto_const_nhds (x := L + 3 / 2).mul hp_m).mul hP_n).sub
        (((hc2.mul hp_m).mul hP_n1).sub ((hc3.mul hp_m1).mul hP_n))
    simp only [constMassXmLaguerrePoly_def, constMassDenomEval_def, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at htot ⊢
    convert htot.congr' ?_ using 2
    · ring
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hf : 1 + α * r ^ 2 ≠ 0 := (deformingFn_pos hα r).ne'
      simp only [pdmXmJacobiPoly_def, xmJacobiPoly_def, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
        Polynomial.eval_X, ptParamA_def, ptParamB_def, deformingFn_def]
      field_simp [hα.ne', hf]; ring
  | typeIII =>
    have hp_m := tendsto_pdmDenomPoly_zero .typeIII m L hω r
    have hp_m1 : Tendsto (fun α ↦
        (if m = 0 then 0 else
          ptDenomPoly .typeIII (m - 1) (ptParamA L - 1) (ptParamB α ω - 1)).eval
          ((1 - α * r ^ 2) / (1 + α * r ^ 2)))
        (𝓝[>] 0)
        (𝓝 ((if m = 0 then 0 else
          (constMassDenomPoly .typeIII (m - 1) (L - 1)).comp (-X)).eval
          ((1 / 2 : ℝ) * ω * r ^ 2))) := by
      cases m with
      | zero => simp
      | succ k =>
        have h := tendsto_jacobiPoly_shifted_zero (-L - 1 / 2) (-1) 0 hω r k
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.eval_comp,
          Polynomial.eval_neg, Polynomial.eval_X, constMassDenomPoly_def, ptDenomPoly_def,
          ptParamA_def, ptParamB_def] at h ⊢
        convert h using 3 <;> ring_nf
    have hP_n : Tendsto (fun α ↦
        (Polynomial.jacobiPoly ℝ (ptParamA L + 1 / 2) (ptParamB α ω + 1 / 2) n).eval
          ((1 - α * r ^ 2) / (1 + α * r ^ 2)))
        (𝓝[>] 0) (𝓝 ((Polynomial.genLaguerre ℝ (L + 3 / 2) n).eval ((1 / 2 : ℝ) * ω * r ^ 2))) := by
      have h := tendsto_jacobiPoly_shifted_zero (L + 3 / 2) 1 1 hω r n
      simp only [ptParamA_def, ptParamB_def] at h ⊢
      convert h using 3 <;> ring_nf
    have hP_n1 : Tendsto (fun α ↦
        (if n = 0 then 0 else
          Polynomial.jacobiPoly ℝ (ptParamA L + 3 / 2) (ptParamB α ω + 3 / 2) (n - 1)).eval
          ((1 - α * r ^ 2) / (1 + α * r ^ 2)))
        (𝓝[>] 0)
        (𝓝 ((if n = 0 then 0 else Polynomial.genLaguerre ℝ (L + 5 / 2) (n - 1)).eval
          ((1 / 2 : ℝ) * ω * r ^ 2))) := by
      cases n with
      | zero => simp
      | succ k =>
        have h := tendsto_jacobiPoly_shifted_zero (L + 5 / 2) 1 2 hω r k
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ptParamA_def, ptParamB_def]
        convert h using 3 <;> ring_nf
    have hc1 : Tendsto (fun α : ℝ ↦
        (1 / deformingFn α r) * (L + 3 / 2 - α * r ^ 2 -
          (1 / 2 : ℝ) * ptDelta α ω * r ^ 2))
        (𝓝[>] 0) (𝓝 (L + 3 / 2 - (1 / 2 : ℝ) * ω * r ^ 2)) := by
      have h2 := ((tendsto_const_nhds (x := L + 3 / 2).sub
        (hid.mul_const (r ^ 2))).sub
        ((hD.const_mul (1 / 2 : ℝ)).mul_const (r ^ 2)))
      rw [zero_mul, sub_zero] at h2
      have hm := hf1.mul h2
      rw [show 1 * (L + 3 / 2 - 1 / 2 * ω * r ^ 2) =
        L + 3 / 2 - (1 / 2 : ℝ) * ω * r ^ 2 by ring] at hm
      exact hm.congr fun α ↦ by ring
    have hc2 : Tendsto (fun α : ℝ ↦
        (r ^ 2 / deformingFn α r ^ 2) * (α * ((n : ℝ) + L + 7 / 2) + ptDelta α ω / 2))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * ω * r ^ 2)) := by
      have h2 := (hid.mul_const ((n : ℝ) + L + 7 / 2)).add (hD.div_const 2)
      rw [zero_mul, zero_add] at h2
      have hm := ((hf1.pow 2).const_mul (r ^ 2)).mul h2
      rw [show r ^ 2 * 1 ^ 2 * (ω / 2) = (1 / 2 : ℝ) * ω * r ^ 2 by ring] at hm
      exact hm.congr fun α ↦ by ring
    have hc3 : Tendsto (fun α : ℝ ↦
        (r ^ 2 / deformingFn α r ^ 2) * (α * ((m : ℝ) - L - 3 / 2) - ptDelta α ω / 2))
        (𝓝[>] 0) (𝓝 (-(1 / 2 : ℝ) * ω * r ^ 2)) := by
      have h2 := (hid.mul_const ((m : ℝ) - L - 3 / 2)).sub (hD.div_const 2)
      rw [zero_mul, zero_sub] at h2
      have hm := ((hf1.pow 2).const_mul (r ^ 2)).mul h2
      rw [show r ^ 2 * 1 ^ 2 * -(ω / 2) = -(1 / 2 : ℝ) * ω * r ^ 2 by ring] at hm
      exact hm.congr fun α ↦ by ring
    simp only [pdmDenomPoly_def] at hp_m
    have hcomp_m : ((constMassDenomPoly .typeIII m L).comp (-X)).eval ((1 / 2 : ℝ) * ω * r ^ 2) =
        (constMassDenomPoly .typeIII m L).eval (-(1 / 2 : ℝ) * ω * r ^ 2) := by
      simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
      congr 1; ring
    have htot :=
      ((hc1.mul hp_m).mul hP_n).sub (((hc2.mul hp_m).mul hP_n1).sub ((hc3.mul hp_m1).mul hP_n))
    simp only [constMassXmLaguerrePoly_def, constMassDenomEval_def, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hcomp_m] at htot ⊢
    convert htot.congr' ?_ using 2
    · ring
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hf : 1 + α * r ^ 2 ≠ 0 := (deformingFn_pos hα r).ne'
      simp only [pdmXmJacobiPoly_def, xmJacobiPoly_def, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X, ptParamA_def, ptParamB_def, deformingFn_def]
      field_simp [hα.ne', hf]; ring

end Papers.arxiv_2512_16510
