module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Carlos Gustavo Moreira, Zhichao
   Wang, Yiwei Zhang, "On fast Lyapunov spectra for Markov-Rényi maps", arXiv:2506.16291v1,
   https://arxiv.org/abs/2506.16291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_2506_16291.Defs

/-!
# Definitions for Classical Lyapunov Spectrum and Geometric Pressure

Core definitions for Theorem 1.5 (`MR_FMWZ.tex:184-190`, citing Iommi 2010,
Theorem 4.1):

* `MarkovRenyiMap.HasTemperedDistortion`: the tempered distortion condition
  (Remark 1.2, Equation (4)).
* `MarkovRenyiMap.geometricPartitionSum`: order-`n` partition sum for the geometric potential
  `-t log |T'|`.
* `MarkovRenyiMap.geometricPressure`: geometric pressure `P(t)` of `T` for `-t log |T'|`.
* `MarkovRenyiMap.lyapunovSpectrumDomain`: finite domain `{α ≥ 0 | J(α).Nonempty}` of `L(·)`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16291

open Set Filter Topology
open scoped ENNReal

namespace MarkovRenyiMap

/-- The **tempered distortion property** (Equation (4), `MR_FMWZ.tex:141-144`): there
exists a positive sequence `ρ : ℕ → ℝ` decreasing to `0` such that on every order-`n` cylinder
`I_n(w)` and for all `x, y ∈ I_n(w)`, `|(T^n)'(x)| / |(T^n)'(y)| ≤ exp(n * ρ n)`. -/
def HasTemperedDistortion (M : MarkovRenyiMap) : Prop :=
  ∃ ρ : ℕ → ℝ, (∀ n : ℕ, 0 < ρ n) ∧ Antitone ρ ∧ Tendsto ρ atTop (𝓝 0) ∧
    ∀ (n : ℕ) (w : Fin n → ℕ+) (x y : ℝ),
      x ∈ M.cylinder w → y ∈ M.cylinder w →
      |deriv (M.toFun^[n]) x| / |deriv (M.toFun^[n]) y| ≤ Real.exp ((n : ℝ) * ρ n)

lemma hasTemperedDistortion_def (M : MarkovRenyiMap) :
    M.HasTemperedDistortion =
      (∃ ρ : ℕ → ℝ, (∀ n : ℕ, 0 < ρ n) ∧ Antitone ρ ∧ Tendsto ρ atTop (𝓝 0) ∧
        ∀ (n : ℕ) (w : Fin n → ℕ+) (x y : ℝ),
          x ∈ M.cylinder w → y ∈ M.cylinder w →
          |deriv (M.toFun^[n]) x| / |deriv (M.toFun^[n]) y| ≤ Real.exp ((n : ℝ) * ρ n)) :=
  rfl

/-- Order-`n` geometric partition sum `Z_n(t) = ∑_{w ∈ ℕ+^n} sup_{x ∈ I_n(w)} |(T^n)'(x)|^{-t}`
for the potential `-t log |T'|`. -/
noncomputable def geometricPartitionSum (M : MarkovRenyiMap) (t : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑' w : Fin n → ℕ+, ⨆ x ∈ M.cylinder w, ENNReal.ofReal (|deriv (M.toFun^[n]) x| ^ (-t))

lemma geometricPartitionSum_def (M : MarkovRenyiMap) (t : ℝ) (n : ℕ) :
    M.geometricPartitionSum t n =
      ∑' w : Fin n → ℕ+, ⨆ x ∈ M.cylinder w, ENNReal.ofReal (|deriv (M.toFun^[n]) x| ^ (-t)) :=
  rfl

/-- Geometric pressure function `P(t)` of a Markov-Rényi map `M`, i.e., the topological pressure
for `M` and the geometric potential `-t log |T'|`, given by
`lim_{n → ∞} (1 / n) log ∑_{w ∈ ℕ+^n} sup_{x ∈ I_n(w)} |(T^n)'(x)|^{-t}` in `EReal`. -/
noncomputable def geometricPressure (M : MarkovRenyiMap) (t : ℝ) : EReal :=
  liminf (fun n : ℕ ↦ ENNReal.log (M.geometricPartitionSum t n) / ((n : ℝ) : EReal)) atTop

lemma geometricPressure_def (M : MarkovRenyiMap) (t : ℝ) :
    M.geometricPressure t =
      liminf (fun n : ℕ ↦ ENNReal.log (M.geometricPartitionSum t n) / ((n : ℝ) : EReal)) atTop :=
  rfl

/-- The domain `{α ∈ [0, ∞) | J(α).Nonempty}` of the classical Lyapunov spectrum `L(·)`. -/
def lyapunovSpectrumDomain (M : MarkovRenyiMap) : Set ℝ :=
  {α : ℝ | 0 ≤ α ∧ (M.lyapunovLevelSet (ENNReal.ofReal α)).Nonempty}

lemma lyapunovSpectrumDomain_def (M : MarkovRenyiMap) :
    M.lyapunovSpectrumDomain =
      {α : ℝ | 0 ≤ α ∧ (M.lyapunovLevelSet (ENNReal.ofReal α)).Nonempty} :=
  rfl

@[simp]
lemma mem_lyapunovSpectrumDomain_iff {M : MarkovRenyiMap} {α : ℝ} :
    α ∈ M.lyapunovSpectrumDomain ↔ 0 ≤ α ∧ (M.lyapunovLevelSet (ENNReal.ofReal α)).Nonempty :=
  Iff.rfl

end MarkovRenyiMap

end Papers.arxiv_2506_16291
