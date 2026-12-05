module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Nagel, "On the $L_2$-discrepancy of
   Latin hypercubes", arXiv:2502.20828, https://arxiv.org/abs/2502.20828v1, DOI:
   https://doi.org/10.1007/s00605-025-02065-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Basic

/-!
# Energy Triples and Torus Fourier Spectrum

Generalized energy triples on $[0, 1)$, periodic and extreme $\mathcal{T}$-energies on the
$d$-dimensional discretized torus $G = \frac{1}{M} \{0, 1, \dots, M-1\}^d$, constant-row excess
$\varepsilon_{\mathcal{T}}(w_r)$, and the discrete Fourier eigenvalue diagonalization of canonical
periodic energies.

## Main declarations

* `Papers.arxiv_2502_20828.energyEta`, `Papers.arxiv_2502_20828.energyEoe`,
  `Papers.arxiv_2502_20828.energyEte`, `Papers.arxiv_2502_20828.energyRowSum`,
  `Papers.arxiv_2502_20828.IsEnergyTriple`, `Papers.arxiv_2502_20828.IsEnergyTripleOf`
* `Papers.arxiv_2502_20828.canonicalEtp`,
  `Papers.arxiv_2502_20828.isEnergyTriple_canonicalEtp`,
  `Papers.arxiv_2502_20828.discrepancyEta`, `Papers.arxiv_2502_20828.discrepancyEtp`,
  `Papers.arxiv_2502_20828.sinProdEtp`,
  `Papers.arxiv_2502_20828.not_exists_canonicalEtp_sinProdEtp`
* `Papers.arxiv_2502_20828.torusCoord`, `Papers.arxiv_2502_20828.torusPoint`,
  `Papers.arxiv_2502_20828.discretizedTorus`, `Papers.arxiv_2502_20828.extremeEnergy`,
  `Papers.arxiv_2502_20828.periodicEnergy`, `Papers.arxiv_2502_20828.excessEnergy`
* `Papers.arxiv_2502_20828.constRowWeight`,
  `Papers.arxiv_2502_20828.excessEnergy_constRowWeight`
* `Papers.arxiv_2502_20828.fourierEigenvalue`, `Papers.arxiv_2502_20828.fourierEigenvalueC`,
  `Papers.arxiv_2502_20828.periodicEnergy_canonicalEtp_eq_fourier`

## Source correspondence

* `sn-article.tex` (`arXiv:2502.20828v1`):
  `\label{def:energy_triple}`, `\label{thm:svd_energy}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_20828

open PaperLib

/-! ### 1. Energy Triples and Canonical Construction -/

/-- The auxiliary 1D profile $\eta(s) := \eta_2^{\mathrm{p}}(s, 0)$ of an energy triple. -/
def energyEta (etp : ℝ → ℝ → ℝ) (s : ℝ) : ℝ := etp s 0
theorem energyEta_def (etp : ℝ → ℝ → ℝ) : energyEta etp = fun s ↦ etp s 0 := rfl
@[simp, grind =] theorem energyEta_apply (etp : ℝ → ℝ → ℝ) (s : ℝ) :
    energyEta etp s = etp s 0 := rfl

/-- The 1-point extreme potential $\eta_1^{\mathrm{e}}(s) := \eta(0) - \eta(s)$. -/
def energyEoe (etp : ℝ → ℝ → ℝ) (s : ℝ) : ℝ := energyEta etp 0 - energyEta etp s
theorem energyEoe_def (etp : ℝ → ℝ → ℝ) :
    energyEoe etp = fun s ↦ energyEta etp 0 - energyEta etp s := rfl
@[simp, grind =] theorem energyEoe_apply (etp : ℝ → ℝ → ℝ) (s : ℝ) :
    energyEoe etp s = energyEta etp 0 - energyEta etp s := rfl

/-- The 2-point extreme potential
$\eta_2^{\mathrm{e}}(s, t) := \eta(0) - \eta(s) - \eta(t) + \eta_2^{\mathrm{p}}(s, t)$. -/
def energyEte (etp : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  energyEta etp 0 - energyEta etp s - energyEta etp t + etp s t
theorem energyEte_def (etp : ℝ → ℝ → ℝ) :
    energyEte etp = fun s t ↦ energyEta etp 0 - energyEta etp s - energyEta etp t + etp s t := rfl
@[simp, grind =] theorem energyEte_apply (etp : ℝ → ℝ → ℝ) (s t : ℝ) :
    energyEte etp s t = energyEta etp 0 - energyEta etp s - energyEta etp t + etp s t := rfl

/-- Constant grid row sum $T(M) := \sum_{n=0}^{M-1} \eta_2^{\mathrm{p}}(0, n/M)$. -/
noncomputable def energyRowSum (etp : ℝ → ℝ → ℝ) (M : ℕ) : ℝ :=
  ∑ n : Fin M, etp 0 ((n : ℝ) / (M : ℝ))
theorem energyRowSum_def (etp : ℝ → ℝ → ℝ) (M : ℕ) :
    energyRowSum etp M = ∑ n : Fin M, etp 0 ((n : ℝ) / (M : ℝ)) := rfl

/-- Predicate asserting that `etp` defines an energy triple on $[0, 1)$. -/
def IsEnergyTriple (etp : ℝ → ℝ → ℝ) : Prop :=
  (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ Set.Ico (0 : ℝ) 1, etp s t = etp t s) ∧
    ∀ M : ℕ, 1 ≤ M → ∀ m : Fin M,
      ∑ n : Fin M, etp ((m : ℝ) / (M : ℝ)) ((n : ℝ) / (M : ℝ)) =
        ∑ n : Fin M, etp 0 ((n : ℝ) / (M : ℝ))
theorem isEnergyTriple_def (etp : ℝ → ℝ → ℝ) : IsEnergyTriple etp ↔
    (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ Set.Ico (0 : ℝ) 1, etp s t = etp t s) ∧
      ∀ M : ℕ, 1 ≤ M → ∀ m : Fin M,
        ∑ n : Fin M, etp ((m : ℝ) / (M : ℝ)) ((n : ℝ) / (M : ℝ)) =
          ∑ n : Fin M, etp 0 ((n : ℝ) / (M : ℝ)) := Iff.rfl
@[simp, grind =] theorem isEnergyTriple_iff (etp : ℝ → ℝ → ℝ) : IsEnergyTriple etp ↔
    (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ Set.Ico (0 : ℝ) 1, etp s t = etp t s) ∧
      ∀ M : ℕ, 1 ≤ M → ∀ m : Fin M,
        ∑ n : Fin M, etp ((m : ℝ) / (M : ℝ)) ((n : ℝ) / (M : ℝ)) = energyRowSum etp M := Iff.rfl

/-- Predicate asserting that `(etp, eoe, ete)` is an energy triple on $[0, 1)$. -/
def IsEnergyTripleOf (etp : ℝ → ℝ → ℝ) (eoe : ℝ → ℝ) (ete : ℝ → ℝ → ℝ) : Prop :=
  IsEnergyTriple etp ∧ (∀ s ∈ Set.Ico (0 : ℝ) 1, eoe s = energyEoe etp s) ∧
    (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ Set.Ico (0 : ℝ) 1, ete s t = energyEte etp s t)
theorem isEnergyTripleOf_def (etp : ℝ → ℝ → ℝ) (eoe : ℝ → ℝ) (ete : ℝ → ℝ → ℝ) :
    IsEnergyTripleOf etp eoe ete ↔ IsEnergyTriple etp ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1, eoe s = energyEoe etp s) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ Set.Ico (0 : ℝ) 1, ete s t = energyEte etp s t) := Iff.rfl
@[simp, grind =] theorem isEnergyTripleOf_iff (etp : ℝ → ℝ → ℝ) (eoe : ℝ → ℝ)
    (ete : ℝ → ℝ → ℝ) : IsEnergyTripleOf etp eoe ete ↔ IsEnergyTriple etp ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1, eoe s = energyEoe etp s) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ Set.Ico (0 : ℝ) 1, ete s t = energyEte etp s t) := Iff.rfl

private lemma fin_div_mem_Ico {M : ℕ} (hM : 1 ≤ M) (m : Fin M) :
    (m : ℝ) / (M : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  exact ⟨div_nonneg (Nat.cast_nonneg _) hMpos.le, (div_lt_one hMpos).mpr (by exact_mod_cast m.isLt)⟩

/-- Symmetry of `etp` on $[0, 1)^2$ for any energy triple. -/
theorem IsEnergyTriple.symm {etp : ℝ → ℝ → ℝ} (hetp : IsEnergyTriple etp) {s t : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1) : etp s t = etp t s :=
  hetp.1 s hs t ht

/-- Constant row sum identity $\sum_{n=0}^{M-1} \eta_2^{\mathrm{p}}(m/M, n/M) = T(M)$. -/
theorem IsEnergyTriple.rowSum_eq {etp : ℝ → ℝ → ℝ} (hetp : IsEnergyTriple etp) {M : ℕ}
    (hM : 1 ≤ M) (m : Fin M) :
    ∑ n : Fin M, etp ((m : ℝ) / (M : ℝ)) ((n : ℝ) / (M : ℝ)) = energyRowSum etp M :=
  hetp.2 M hM m

/-- Constant column sum identity $\sum_{m=0}^{M-1} \eta_2^{\mathrm{p}}(m/M, n/M) = T(M)$. -/
theorem IsEnergyTriple.colSum_eq {etp : ℝ → ℝ → ℝ} (hetp : IsEnergyTriple etp) {M : ℕ}
    (hM : 1 ≤ M) (n : Fin M) :
    ∑ m : Fin M, etp ((m : ℝ) / (M : ℝ)) ((n : ℝ) / (M : ℝ)) = energyRowSum etp M := by
  calc ∑ m : Fin M, etp ((m : ℝ) / (M : ℝ)) ((n : ℝ) / (M : ℝ))
      = ∑ m : Fin M, etp ((n : ℝ) / (M : ℝ)) ((m : ℝ) / (M : ℝ)) :=
        Finset.sum_congr rfl fun m _ ↦ hetp.symm (fin_div_mem_Ico hM m) (fin_div_mem_Ico hM n)
    _ = energyRowSum etp M := hetp.rowSum_eq hM n

private lemma IsEnergyTriple.sum_energyEta_eq {etp : ℝ → ℝ → ℝ} (hetp : IsEnergyTriple etp)
    {M : ℕ} (hM : 1 ≤ M) :
    ∑ m : Fin M, energyEta etp ((m : ℝ) / (M : ℝ)) = energyRowSum etp M := by
  simpa [energyEta_apply] using hetp.colSum_eq hM ⟨0, hM⟩

/-- Canonical two-point potential $\eta_2^{\mathrm{p}}(s, t) := \eta(|s - t|)$. -/
def canonicalEtp (η : ℝ → ℝ) (s t : ℝ) : ℝ := η |s - t|
theorem canonicalEtp_def (η : ℝ → ℝ) : canonicalEtp η = fun s t ↦ η |s - t| := rfl
@[simp, grind =] theorem canonicalEtp_apply (η : ℝ → ℝ) (s t : ℝ) :
    canonicalEtp η s t = η |s - t| := rfl

private def finShiftEquiv {M : ℕ} (hM : 1 ≤ M) (m : Fin M) : Fin M ≃ Fin M where
  toFun k := ⟨(m.1 + k.1) % M, Nat.mod_lt _ hM⟩
  invFun n := ⟨(n.1 + (M - m.1)) % M, Nat.mod_lt _ hM⟩
  left_inv k := Fin.ext <| by
    have hm := m.isLt; have hk := k.isLt; dsimp only
    rcases lt_or_ge (m.1 + k.1) M with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, show m.1 + k.1 + (M - m.1) = k.1 + M by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · rw [(Nat.mod_eq_sub_mod hge).trans (Nat.mod_eq_of_lt (by omega)),
        show m.1 + k.1 - M + (M - m.1) = k.1 by omega, Nat.mod_eq_of_lt hk]
  right_inv n := Fin.ext <| by
    have hm := m.isLt; have hn := n.isLt; dsimp only
    rcases lt_or_ge n.1 m.1 with hlt | hge
    · rw [Nat.mod_eq_of_lt (by omega : n.1 + (M - m.1) < M),
        show m.1 + (n.1 + (M - m.1)) = n.1 + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hn]
    · have h1 : (n.1 + (M - m.1)) % M = n.1 - m.1 := by
        rw [Nat.mod_eq_sub_mod (by omega), show n.1 + (M - m.1) - M = n.1 - m.1 by omega,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, show m.1 + (n.1 - m.1) = n.1 by omega, Nat.mod_eq_of_lt hn]

/-- Canonical energy triple construction: if $\eta(s) = \eta(1 - s)$ for $s \in (0, 1)$, then
$(s, t) \mapsto \eta(|s - t|)$ defines an energy triple. -/
theorem isEnergyTriple_canonicalEtp {η : ℝ → ℝ}
    (hη : ∀ s ∈ Set.Ioo (0 : ℝ) 1, η s = η (1 - s)) : IsEnergyTriple (canonicalEtp η) := by
  refine ⟨fun s _ t _ ↦ by simp [abs_sub_comm], fun M hM m ↦ ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  refine (Fintype.sum_equiv (finShiftEquiv hM m).symm _
    (fun k ↦ canonicalEtp η 0 ((k : ℝ) / (M : ℝ))) fun n ↦ ?_).trans ?_
  · set k : Fin M := (finShiftEquiv hM m).symm n
    have hn : n = finShiftEquiv hM m k := (Equiv.apply_symm_apply (finShiftEquiv hM m) n).symm
    rw [hn]; simp only [canonicalEtp_apply, zero_sub, abs_neg, abs_div, Nat.abs_cast]
    have hm := m.isLt; have hk := k.isLt
    have hval : (finShiftEquiv hM m k : ℕ) = (m.1 + k.1) % M := rfl
    change η |((m : ℝ) / (M : ℝ)) - ((finShiftEquiv hM m k : ℕ) : ℝ) / (M : ℝ)| = _
    rw [hval]; rcases lt_or_ge (m.1 + k.1) M with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]; push_cast; congr 1
      rw [show (m : ℝ) / (M : ℝ) - ((m : ℝ) + (k : ℝ)) / (M : ℝ) = -((k : ℝ) / (M : ℝ)) by ring,
        abs_neg, abs_div, Nat.abs_cast, Nat.abs_cast]
    · have h1 : (m.1 + k.1) % M = m.1 + k.1 - M :=
        (Nat.mod_eq_sub_mod hge).trans (Nat.mod_eq_of_lt (by omega))
      rw [h1, show ((m.1 + k.1 - M : ℕ) : ℝ) = (m : ℝ) + (k : ℝ) - (M : ℝ) by zify [hge]]
      have hsub : (m : ℝ) / (M : ℝ) - ((m : ℝ) + (k : ℝ) - (M : ℝ)) / (M : ℝ) =
          1 - (k : ℝ) / (M : ℝ) := by field_simp; ring
      have hmem : (k : ℝ) / (M : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by exact_mod_cast (by omega : 0 < k.1)) hMpos,
          (div_lt_one hMpos).mpr (by exact_mod_cast hk)⟩
      rw [hsub, abs_of_nonneg (sub_nonneg.mpr hmem.2.le), ← hη _ hmem]
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [canonicalEtp_apply, abs_div]

/-- Canonical $L_2$-discrepancy profile $\eta(s) = \frac{1}{2} - s + s^2$. -/
noncomputable def discrepancyEta (s : ℝ) : ℝ := 1 / 2 - s + s ^ 2
theorem discrepancyEta_def : discrepancyEta = fun s ↦ 1 / 2 - s + s ^ 2 := rfl
@[simp, grind =] theorem discrepancyEta_apply (s : ℝ) : discrepancyEta s = 1 / 2 - s + s ^ 2 := rfl

/-- Periodic $L_2$-discrepancy two-point potential $\frac{1}{2} - |s - t| + (s - t)^2$. -/
noncomputable def discrepancyEtp (s t : ℝ) : ℝ := 1 / 2 - |s - t| + (s - t) ^ 2
theorem discrepancyEtp_def : discrepancyEtp = fun s t ↦ 1 / 2 - |s - t| + (s - t) ^ 2 := rfl
@[simp, grind =] theorem discrepancyEtp_apply (s t : ℝ) :
    discrepancyEtp s t = 1 / 2 - |s - t| + (s - t) ^ 2 := rfl

/-- `discrepancyEtp` is the canonical construction via `discrepancyEta`. -/
theorem discrepancyEtp_eq_canonical (s t : ℝ) :
    discrepancyEtp s t = canonicalEtp discrepancyEta s t := by simp [sq_abs]

/-- `discrepancyEtp` defines an energy triple. -/
theorem isEnergyTriple_discrepancyEtp : IsEnergyTriple discrepancyEtp := by
  rw [show discrepancyEtp = canonicalEtp discrepancyEta from
    funext fun s ↦ funext fun t ↦ discrepancyEtp_eq_canonical s t]
  exact isEnergyTriple_canonicalEtp fun s _ ↦ by simp; ring

/-- 1-point extreme discrepancy potential $\eta_1^{\mathrm{e}}(s) = s(1 - s)$ for $s \ge 0$. -/
theorem energyEoe_discrepancyEtp_eq {s : ℝ} (hs : 0 ≤ s) :
    energyEoe discrepancyEtp s = s * (1 - s) := by simp [abs_of_nonneg hs]; ring

/-- 2-point extreme discrepancy potential $\eta_2^{\mathrm{e}}(s, t) = 2(\min(s, t) - st)$
for $s, t \ge 0$. -/
theorem energyEte_discrepancyEtp_eq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    energyEte discrepancyEtp s t = 2 * (min s t - s * t) := by
  simp only [energyEte_apply, energyEta_apply, discrepancyEtp_apply, sub_zero, abs_zero,
    abs_of_nonneg hs, abs_of_nonneg ht]
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, abs_of_nonpos (sub_nonpos.mpr hst)]; ring
  · rw [min_eq_right hts, abs_of_nonneg (sub_nonneg.mpr hts)]; ring

private lemma sum_range_cast (M : ℕ) :
    2 * ∑ i ∈ Finset.range M, (i : ℝ) = (M : ℝ) * ((M : ℝ) - 1) := by
  induction M with
  | zero => simp | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_range_cast_sq (M : ℕ) :
    6 * ∑ i ∈ Finset.range M, (i : ℝ) ^ 2 = ((M : ℝ) - 1) * (M : ℝ) * (2 * (M : ℝ) - 1) := by
  induction M with
  | zero => simp | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- Exact row sum $T(M) = \frac{2M^2 + 1}{6M}$ for the $L_2$-discrepancy energy triple. -/
theorem energyRowSum_discrepancyEtp {M : ℕ} (hM : 1 ≤ M) :
    energyRowSum discrepancyEtp M = (2 * (M : ℝ) ^ 2 + 1) / (6 * (M : ℝ)) := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  rw [energyRowSum_def]
  have hterm (n : Fin M) : discrepancyEtp 0 ((n : ℝ) / (M : ℝ)) =
      1 / 2 - (n : ℝ) / (M : ℝ) + (n : ℝ) ^ 2 / (M : ℝ) ^ 2 := by
    rw [discrepancyEtp_apply, zero_sub, abs_neg, abs_of_nonneg (by positivity)]; ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ 1 / 2 - (i : ℝ) / (M : ℝ) +
    (i : ℝ) ^ 2 / (M : ℝ) ^ 2), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_div]
  have hs1 : ∑ i ∈ Finset.range M, (i : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
    linarith [sum_range_cast M]
  have hs2 : ∑ i ∈ Finset.range M, (i : ℝ) ^ 2 =
      ((M : ℝ) - 1) * (M : ℝ) * (2 * (M : ℝ) - 1) / 6 := by linarith [sum_range_cast_sq M]
  rw [hs1, hs2]; field_simp; ring

/-- Non-canonical trigonometric two-point potential $\sin(2\pi s)\sin(2\pi t)$. -/
noncomputable def sinProdEtp (s t : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * s) * Real.sin (2 * Real.pi * t)
theorem sinProdEtp_def :
    sinProdEtp = fun s t ↦ Real.sin (2 * Real.pi * s) * Real.sin (2 * Real.pi * t) := rfl
@[simp, grind =] theorem sinProdEtp_apply (s t : ℝ) :
    sinProdEtp s t = Real.sin (2 * Real.pi * s) * Real.sin (2 * Real.pi * t) := rfl

private def finNegEquiv {M : ℕ} (hM : 1 ≤ M) : Fin M ≃ Fin M where
  toFun n := ⟨(M - n.1) % M, Nat.mod_lt _ hM⟩
  invFun n := ⟨(M - n.1) % M, Nat.mod_lt _ hM⟩
  left_inv n := Fin.ext <| by
    have hn := n.isLt; dsimp only
    rcases Nat.eq_zero_or_pos n.1 with h0 | hpos
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (by omega : M - n.1 < M), show M - (M - n.1) = n.1 by omega,
        Nat.mod_eq_of_lt hn]
  right_inv n := Fin.ext <| by
    have hn := n.isLt; dsimp only
    rcases Nat.eq_zero_or_pos n.1 with h0 | hpos
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (by omega : M - n.1 < M), show M - (M - n.1) = n.1 by omega,
        Nat.mod_eq_of_lt hn]

private lemma finNegEquiv_val {M : ℕ} (hM : 1 ≤ M) (n : Fin M) (hpos : 0 < n.1) :
    ((finNegEquiv hM n : Fin M) : ℝ) = (M : ℝ) - (n : ℝ) := by
  have hm := n.isLt; change (((M - n.1) % M : ℕ) : ℝ) = (M : ℝ) - (n : ℝ)
  rw [Nat.mod_eq_of_lt (by omega : M - n.1 < M), Nat.cast_sub hm.le]

private lemma finNegEquiv_zero {M : ℕ} (hM : 1 ≤ M) {n : Fin M} (h0 : n.1 = 0) :
    ((finNegEquiv hM n : Fin M) : ℕ) = 0 := by simp [finNegEquiv, h0]

private lemma sum_sin_two_pi_mul_nat_div (j M : ℕ) :
    ∑ n : Fin M, Real.sin (2 * Real.pi * (j : ℝ) * (n : ℝ) / (M : ℝ)) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hneg : ∑ n : Fin M, Real.sin (2 * Real.pi * (j : ℝ) * (n : ℝ) / (M : ℝ)) =
      ∑ n : Fin M, -Real.sin (2 * Real.pi * (j : ℝ) * (n : ℝ) / (M : ℝ)) := by
    refine Fintype.sum_equiv (finNegEquiv hM) _ _ fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n.1 with h0 | hpos
    · simp [h0, finNegEquiv_zero hM h0]
    · rw [finNegEquiv_val hM n hpos,
        show 2 * Real.pi * (j : ℝ) * ((M : ℝ) - (n : ℝ)) / (M : ℝ) =
          (j : ℝ) * (2 * Real.pi) - 2 * Real.pi * (j : ℝ) * (n : ℝ) / (M : ℝ) by field_simp,
        Real.sin_nat_mul_two_pi_sub]; ring
  rw [Finset.sum_neg_distrib] at hneg; linarith

/-- `sinProdEtp` defines an energy triple. -/
theorem isEnergyTriple_sinProdEtp : IsEnergyTriple sinProdEtp := by
  refine ⟨fun s _ t _ ↦ mul_comm _ _, fun M _ m ↦ ?_⟩
  simp only [sinProdEtp_apply, ← Finset.mul_sum]
  have hsum : ∑ n : Fin M, Real.sin (2 * Real.pi * ((n : ℝ) / (M : ℝ))) = 0 := by
    simpa [mul_div_assoc] using sum_sin_two_pi_mul_nat_div 1 M
  simp [hsum]

/-- Row sum $T(M) = 0$ for `sinProdEtp`. -/
theorem energyRowSum_sinProdEtp (M : ℕ) : energyRowSum sinProdEtp M = 0 := by
  simp [energyRowSum_def, sinProdEtp_apply]

/-- `sinProdEtp` does not arise from any canonical symmetric construction $\eta(|s - t|)$. -/
theorem not_exists_canonicalEtp_sinProdEtp :
    ¬ ∃ η : ℝ → ℝ, (∀ s ∈ Set.Ioo (0 : ℝ) 1, η s = η (1 - s)) ∧
      ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ Set.Ico (0 : ℝ) 1,
        sinProdEtp s t = canonicalEtp η s t := by
  rintro ⟨η, _, h⟩
  have h0 := h 0 ⟨le_rfl, zero_lt_one⟩ 0 ⟨le_rfl, zero_lt_one⟩
  have h1 := h (1 / 4) ⟨by norm_num, by norm_num⟩ (1 / 4) ⟨by norm_num, by norm_num⟩
  simp only [sinProdEtp_apply, canonicalEtp_apply, sub_self, abs_zero, mul_zero,
    Real.sin_zero] at h0
  simp only [sinProdEtp_apply, canonicalEtp_apply, sub_self, abs_zero] at h1
  rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
    mul_one, ← h0] at h1
  norm_num at h1

/-! ### 2. Discretized Torus, Tensor Kernels, and $\mathcal{T}$-Energies -/

/-- One-dimensional discretized torus coordinate $m / M \in [0, 1)$. -/
noncomputable def torusCoord (M : ℕ) (m : Fin M) : ℝ := (m : ℝ) / (M : ℝ)
theorem torusCoord_def (M : ℕ) : torusCoord M = fun m : Fin M ↦ (m : ℝ) / (M : ℝ) := rfl
@[simp, grind =] theorem torusCoord_apply (M : ℕ) (m : Fin M) :
    torusCoord M m = (m : ℝ) / (M : ℝ) := rfl

/-- Point $\frac{1}{M} m \in [0, 1)^d$ of the $d$-dimensional discretized torus. -/
noncomputable def torusPoint {d : ℕ} (M : ℕ) (m : Fin d → Fin M) : Fin d → ℝ :=
  fun k ↦ torusCoord M (m k)
theorem torusPoint_def {d : ℕ} (M : ℕ) (m : Fin d → Fin M) :
    torusPoint M m = fun k ↦ torusCoord M (m k) := rfl
@[simp, grind =] theorem torusPoint_apply {d : ℕ} (M : ℕ) (m : Fin d → Fin M) (k : Fin d) :
    torusPoint M m k = torusCoord M (m k) := rfl

/-- For $M \ge 1$, every `torusCoord M m` lies in $[0, 1)$. -/
theorem torusCoord_mem_Ico {M : ℕ} (hM : 1 ≤ M) (m : Fin M) :
    torusCoord M m ∈ Set.Ico (0 : ℝ) 1 := fin_div_mem_Ico hM m

/-- For $M \ge 1$, `torusCoord M` is injective. -/
theorem torusCoord_injective {M : ℕ} (hM : 1 ≤ M) : Function.Injective (torusCoord M) := by
  intro m₁ m₂ h; have hM0 : (M : ℝ) ≠ 0 := by positivity
  simp only [torusCoord_apply, div_left_inj₀ hM0] at h; exact Fin.ext (by exact_mod_cast h)

/-- For $M \ge 1$, every `torusPoint M m` lies in `[0, 1)^d`. -/
theorem torusPoint_mem_unitCube {d M : ℕ} (hM : 1 ≤ M) (m : Fin d → Fin M) :
    torusPoint M m ∈ MeasureTheory.unitCube d := by
  rw [PaperLib.MeasureTheory.unitCube_def]
  exact Set.mem_univ_pi.mpr fun k ↦ torusCoord_mem_Ico hM (m k)

/-- For $M \ge 1$, `torusPoint M` is injective. -/
theorem torusPoint_injective {d M : ℕ} (hM : 1 ≤ M) :
    Function.Injective (torusPoint (d := d) M) := by
  intro m₁ m₂ h; ext k; exact congrArg Fin.val (torusCoord_injective hM (congrFun h k))

/-- The $d$-dimensional discretized torus $G = \frac{1}{M}\{0, \dots, M-1\}^d \subset [0, 1)^d$. -/
noncomputable def discretizedTorus (d M : ℕ) : Finset (Fin d → ℝ) := by
  classical exact Finset.univ.image (torusPoint M)
@[simp, grind =] theorem mem_discretizedTorus {d M : ℕ} {x : Fin d → ℝ} :
    x ∈ discretizedTorus d M ↔ ∃ m : Fin d → Fin M, torusPoint M m = x := by
  classical simp [discretizedTorus]

/-- For $M \ge 1$, the discretized torus lies inside `[0, 1)^d`. -/
theorem discretizedTorus_subset_unitCube {d M : ℕ} (hM : 1 ≤ M) :
    (discretizedTorus d M : Set (Fin d → ℝ)) ⊆ MeasureTheory.unitCube d := by
  intro x hx; rcases mem_discretizedTorus.mp hx with ⟨m, rfl⟩; exact torusPoint_mem_unitCube hM m

/-- For $M \ge 1$, `discretizedTorus d M` has cardinality $M^d$. -/
theorem card_discretizedTorus {d M : ℕ} (hM : 1 ≤ M) : (discretizedTorus d M).card = M ^ d := by
  classical rw [discretizedTorus, Finset.card_image_of_injective _ (torusPoint_injective hM)]; simp

/-- Summing over `discretizedTorus d M` agrees with summing over `Fin d → Fin M`. -/
theorem sum_discretizedTorus {d M : ℕ} (hM : 1 ≤ M) {α : Type*} [AddCommMonoid α]
    (f : (Fin d → ℝ) → α) :
    ∑ x ∈ discretizedTorus d M, f x = ∑ m : Fin d → Fin M, f (torusPoint M m) := by
  classical rw [discretizedTorus, Finset.sum_image (fun a _ b _ h ↦ torusPoint_injective hM h)]

/-- Tensor product $\eta_2^{\mathrm{p}}(\mathbf{x}, \mathbf{y}) =
\prod_{k} \eta_2^{\mathrm{p}}(x_k, y_k)$. -/
def etpVec (etp : ℝ → ℝ → ℝ) {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∏ k : Fin d, etp (x k) (y k)
theorem etpVec_def (etp : ℝ → ℝ → ℝ) {d : ℕ} :
    etpVec etp (d := d) = fun x y ↦ ∏ k : Fin d, etp (x k) (y k) := rfl
@[simp, grind =] theorem etpVec_apply (etp : ℝ → ℝ → ℝ) {d : ℕ} (x y : Fin d → ℝ) :
    etpVec etp x y = ∏ k : Fin d, etp (x k) (y k) := rfl

/-- Tensor product $\eta_1^{\mathrm{e}}(\mathbf{x}) = \prod_{k} \eta_1^{\mathrm{e}}(x_k)$. -/
def eoeVec (etp : ℝ → ℝ → ℝ) {d : ℕ} (x : Fin d → ℝ) : ℝ := ∏ k : Fin d, energyEoe etp (x k)
theorem eoeVec_def (etp : ℝ → ℝ → ℝ) {d : ℕ} :
    eoeVec etp (d := d) = fun x ↦ ∏ k : Fin d, energyEoe etp (x k) := rfl
@[simp, grind =] theorem eoeVec_apply (etp : ℝ → ℝ → ℝ) {d : ℕ} (x : Fin d → ℝ) :
    eoeVec etp x = ∏ k : Fin d, energyEoe etp (x k) := rfl

/-- Tensor product $\eta_2^{\mathrm{e}}(\mathbf{x}, \mathbf{y}) =
\prod_{k} \eta_2^{\mathrm{e}}(x_k, y_k)$. -/
def eteVec (etp : ℝ → ℝ → ℝ) {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, energyEte etp (x k) (y k)
theorem eteVec_def (etp : ℝ → ℝ → ℝ) {d : ℕ} :
    eteVec etp (d := d) = fun x y ↦ ∏ k : Fin d, energyEte etp (x k) (y k) := rfl
@[simp, grind =] theorem eteVec_apply (etp : ℝ → ℝ → ℝ) {d : ℕ} (x y : Fin d → ℝ) :
    eteVec etp x y = ∏ k : Fin d, energyEte etp (x k) (y k) := rfl

/-- Extreme $\mathcal{T}$-energy $E_{\mathcal{T}}^{\mathrm{extr}}(w)$ of $w : G \to \mathbb{R}$. -/
noncomputable def extremeEnergy (etp : ℝ → ℝ → ℝ) (d M : ℕ) (w : (Fin d → ℝ) → ℝ) : ℝ :=
  -2 * (∑ x ∈ discretizedTorus d M, w x) * (∑ x ∈ discretizedTorus d M, w x * eoeVec etp x) +
    ∑ x ∈ discretizedTorus d M, ∑ y ∈ discretizedTorus d M, w x * w y * eteVec etp x y
theorem extremeEnergy_def (etp : ℝ → ℝ → ℝ) (d M : ℕ) (w : (Fin d → ℝ) → ℝ) :
    extremeEnergy etp d M w =
      -2 * (∑ x ∈ discretizedTorus d M, w x) * (∑ x ∈ discretizedTorus d M, w x * eoeVec etp x) +
        ∑ x ∈ discretizedTorus d M, ∑ y ∈ discretizedTorus d M, w x * w y * eteVec etp x y := rfl

/-- Extreme $\mathcal{T}$-energy written in terms of explicit $(\eta_1^{\mathrm{e}},
\eta_2^{\mathrm{e}})$. -/
noncomputable def extremeEnergyOf (eoe : ℝ → ℝ) (ete : ℝ → ℝ → ℝ) (d M : ℕ)
    (w : (Fin d → ℝ) → ℝ) : ℝ :=
  -2 * (∑ x ∈ discretizedTorus d M, w x) *
      (∑ x ∈ discretizedTorus d M, w x * ∏ k : Fin d, eoe (x k)) +
    ∑ x ∈ discretizedTorus d M, ∑ y ∈ discretizedTorus d M,
      w x * w y * ∏ k : Fin d, ete (x k) (y k)
theorem extremeEnergyOf_def (eoe : ℝ → ℝ) (ete : ℝ → ℝ → ℝ) (d M : ℕ) (w : (Fin d → ℝ) → ℝ) :
    extremeEnergyOf eoe ete d M w =
      -2 * (∑ x ∈ discretizedTorus d M, w x) *
          (∑ x ∈ discretizedTorus d M, w x * ∏ k : Fin d, eoe (x k)) +
        ∑ x ∈ discretizedTorus d M, ∑ y ∈ discretizedTorus d M,
          w x * w y * ∏ k : Fin d, ete (x k) (y k) := rfl

/-- When `(etp, eoe, ete)` is an energy triple, `extremeEnergyOf` agrees with `extremeEnergy`. -/
theorem extremeEnergyOf_eq_extremeEnergy {etp : ℝ → ℝ → ℝ} {eoe : ℝ → ℝ} {ete : ℝ → ℝ → ℝ}
    (htriple : IsEnergyTripleOf etp eoe ete) {d M : ℕ} (hM : 1 ≤ M) (w : (Fin d → ℝ) → ℝ) :
    extremeEnergyOf eoe ete d M w = extremeEnergy etp d M w := by
  have hmem {x : Fin d → ℝ} (hx : x ∈ discretizedTorus d M) (k : Fin d) :
      x k ∈ Set.Ico (0 : ℝ) 1 := by
    have h := discretizedTorus_subset_unitCube hM hx
    rw [PaperLib.MeasureTheory.unitCube_def] at h
    exact Set.mem_univ_pi.mp h k
  rw [extremeEnergyOf_def, extremeEnergy_def]; congr 1
  · congr 1; exact Finset.sum_congr rfl fun x hx ↦ by
      rw [Finset.prod_congr rfl fun k _ ↦ htriple.2.1 _ (hmem hx k)]; rfl
  · exact Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by
      rw [Finset.prod_congr rfl fun k _ ↦ htriple.2.2 _ (hmem hx k) _ (hmem hy k)]; rfl

/-- Periodic $\mathcal{T}$-energy $E_{\mathcal{T}}^{\mathrm{per}}(w)$ of $w : G \to \mathbb{R}$. -/
noncomputable def periodicEnergy (etp : ℝ → ℝ → ℝ) (d M : ℕ) (w : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ x ∈ discretizedTorus d M, ∑ y ∈ discretizedTorus d M, w x * w y * etpVec etp x y
theorem periodicEnergy_def (etp : ℝ → ℝ → ℝ) (d M : ℕ) (w : (Fin d → ℝ) → ℝ) :
    periodicEnergy etp d M w =
      ∑ x ∈ discretizedTorus d M, ∑ y ∈ discretizedTorus d M, w x * w y * etpVec etp x y := rfl

/-- Excess $\varepsilon_{\mathcal{T}}(w) := E_{\mathcal{T}}^{\mathrm{per}}(w) -
E_{\mathcal{T}}^{\mathrm{extr}}(w)$ of a weight $w : G \to \mathbb{R}$. -/
noncomputable def excessEnergy (etp : ℝ → ℝ → ℝ) (d M : ℕ) (w : (Fin d → ℝ) → ℝ) : ℝ :=
  periodicEnergy etp d M w - extremeEnergy etp d M w
theorem excessEnergy_def (etp : ℝ → ℝ → ℝ) (d M : ℕ) (w : (Fin d → ℝ) → ℝ) :
    excessEnergy etp d M w = periodicEnergy etp d M w - extremeEnergy etp d M w := rfl

/-! ### 3. Constant-Row Weight and Excess Lemma -/

/-- Constant weight $w_r(\mathbf{x}) := r / M$ on $[0, 1)^d$ with row sums equal to $r$. -/
noncomputable def constRowWeight (M : ℕ) (r : ℝ) {d : ℕ} : (Fin d → ℝ) → ℝ :=
  fun _ ↦ r / (M : ℝ)
theorem constRowWeight_def (M : ℕ) (r : ℝ) {d : ℕ} :
    constRowWeight M r (d := d) = fun _ ↦ r / (M : ℝ) := rfl
@[simp, grind =] theorem constRowWeight_apply (M : ℕ) (r : ℝ) {d : ℕ} (x : Fin d → ℝ) :
    constRowWeight M r x = r / (M : ℝ) := rfl

private lemma sum_pi_prod {d M : ℕ} (f : Fin d → Fin M → ℝ) :
    (∑ m : Fin d → Fin M, ∏ k : Fin d, f k (m k)) = ∏ k : Fin d, ∑ i : Fin M, f k i :=
  (Fintype.prod_sum fun k i ↦ f k i).symm

private def piProdEquiv (d M : ℕ) :
    (Fin d → Fin M × Fin M) ≃ (Fin d → Fin M) × (Fin d → Fin M) where
  toFun f := (fun k ↦ (f k).1, fun k ↦ (f k).2)
  invFun p k := (p.1 k, p.2 k)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sum_pi_sum_pi_prod {d M : ℕ} (g : Fin d → Fin M → Fin M → ℝ) :
    (∑ m : Fin d → Fin M, ∑ n : Fin d → Fin M, ∏ k : Fin d, g k (m k) (n k)) =
      ∏ k : Fin d, ∑ i : Fin M, ∑ j : Fin M, g k i j := by
  rw [← Fintype.sum_prod_type']
  calc ∑ p : (Fin d → Fin M) × (Fin d → Fin M), ∏ k : Fin d, g k (p.1 k) (p.2 k)
      = ∑ f : Fin d → Fin M × Fin M, ∏ k : Fin d, g k (f k).1 (f k).2 :=
        (Fintype.sum_equiv (piProdEquiv d M) _ _ fun _ ↦ rfl).symm
    _ = ∏ k : Fin d, ∑ ij : Fin M × Fin M, g k ij.1 ij.2 :=
        (Fintype.prod_sum fun k (ij : Fin M × Fin M) ↦ g k ij.1 ij.2).symm
    _ = ∏ k : Fin d, ∑ i : Fin M, ∑ j : Fin M, g k i j :=
        Finset.prod_congr rfl fun k _ ↦ Fintype.sum_prod_type' (fun i j ↦ g k i j)

private lemma sum_sum_etp_torusCoord {etp : ℝ → ℝ → ℝ} (hetp : IsEnergyTriple etp)
    {M : ℕ} (hM : 1 ≤ M) :
    ∑ i : Fin M, ∑ j : Fin M, etp (torusCoord M i) (torusCoord M j) =
      (M : ℝ) * energyRowSum etp M := by
  simp_rw [show ∀ i : Fin M, ∑ j : Fin M, etp (torusCoord M i) (torusCoord M j) =
    energyRowSum etp M from fun i ↦ hetp.rowSum_eq hM i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private lemma sum_energyEoe_torusCoord {etp : ℝ → ℝ → ℝ} (hetp : IsEnergyTriple etp)
    {M : ℕ} (hM : 1 ≤ M) :
    ∑ i : Fin M, energyEoe etp (torusCoord M i) =
      (M : ℝ) * energyEta etp 0 - energyRowSum etp M := by
  simp only [energyEoe_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [show ∑ i : Fin M, energyEta etp (torusCoord M i) = energyRowSum etp M from
    hetp.sum_energyEta_eq hM]

private lemma sum_sum_energyEte_torusCoord {etp : ℝ → ℝ → ℝ} (hetp : IsEnergyTriple etp)
    {M : ℕ} (hM : 1 ≤ M) :
    ∑ i : Fin M, ∑ j : Fin M, energyEte etp (torusCoord M i) (torusCoord M j) =
      (M : ℝ) * ((M : ℝ) * energyEta etp 0 - energyRowSum etp M) := by
  have hs : ∑ i : Fin M, energyEta etp (torusCoord M i) = energyRowSum etp M :=
    hetp.sum_energyEta_eq hM
  have h1 : ∑ i : Fin M, ∑ _ : Fin M, energyEta etp (torusCoord M i) =
      (M : ℝ) * energyRowSum etp M := by
    calc ∑ i : Fin M, ∑ _ : Fin M, energyEta etp (torusCoord M i)
        = ∑ i : Fin M, (M : ℝ) * energyEta etp (torusCoord M i) := by simp [nsmul_eq_mul]
      _ = (M : ℝ) * ∑ i : Fin M, energyEta etp (torusCoord M i) := (Finset.mul_sum _ _ _).symm
      _ = (M : ℝ) * energyRowSum etp M := by rw [hs]
  have h2 : ∑ _ : Fin M, ∑ j : Fin M, energyEta etp (torusCoord M j) =
      (M : ℝ) * energyRowSum etp M := by
    simp_rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [energyEte_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, sum_sum_etp_torusCoord hetp hM]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Excess of the constant-row weight $w_r(\mathbf{x}) = r/M$ in dimension $d \ge 2$:
$\varepsilon_{\mathcal{T}}(w_r) = M^{d-2} \bigl(T^d + (M\eta(0) - T)^d\bigr) r^2$. -/
theorem excessEnergy_constRowWeight {etp : ℝ → ℝ → ℝ} (hetp : IsEnergyTriple etp)
    {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M) (r : ℝ) :
    excessEnergy etp d M (constRowWeight M r) =
      (M : ℝ) ^ (d - 2) *
        (energyRowSum etp M ^ d + ((M : ℝ) * energyEta etp 0 - energyRowSum etp M) ^ d) *
        r ^ 2 := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hd2 : (M : ℝ) ^ d = (M : ℝ) ^ (d - 2) * (M : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  have hper : periodicEnergy etp d M (constRowWeight M r) =
      (M : ℝ) ^ (d - 2) * energyRowSum etp M ^ d * r ^ 2 := by
    rw [periodicEnergy_def, sum_discretizedTorus hM]
    simp_rw [sum_discretizedTorus hM, constRowWeight_apply, etpVec_apply, torusPoint_apply,
      ← Finset.mul_sum, show r / (M : ℝ) * (r / (M : ℝ)) = (r / (M : ℝ)) ^ 2 by ring]
    rw [sum_pi_sum_pi_prod (fun _ i j ↦ etp (torusCoord M i) (torusCoord M j)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, sum_sum_etp_torusCoord hetp hM,
      mul_pow, ← mul_assoc, mul_comm ((r / (M : ℝ)) ^ 2), mul_assoc, hd2]
    field_simp
  have hext : extremeEnergy etp d M (constRowWeight M r) =
      -(M : ℝ) ^ (d - 2) * ((M : ℝ) * energyEta etp 0 - energyRowSum etp M) ^ d * r ^ 2 := by
    rw [extremeEnergy_def, sum_discretizedTorus hM]
    simp_rw [sum_discretizedTorus hM, constRowWeight_apply, eoeVec_apply, eteVec_apply,
      torusPoint_apply]
    have hsumw : ∑ _ : Fin d → Fin M, r / (M : ℝ) = (M : ℝ) ^ d * (r / (M : ℝ)) := by simp
    have h1 : ∑ m : Fin d → Fin M,
        r / (M : ℝ) * ∏ k : Fin d, energyEoe etp (torusCoord M (m k)) =
        (r / (M : ℝ)) * ((M : ℝ) * energyEta etp 0 - energyRowSum etp M) ^ d := by
      rw [← Finset.mul_sum, sum_pi_prod (fun _ i ↦ energyEoe etp (torusCoord M i)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, sum_energyEoe_torusCoord hetp hM]
    have h2 : ∑ m : Fin d → Fin M, ∑ n : Fin d → Fin M,
        r / (M : ℝ) * (r / (M : ℝ)) *
          ∏ k : Fin d, energyEte etp (torusCoord M (m k)) (torusCoord M (n k)) =
        (r / (M : ℝ)) ^ 2 *
          ((M : ℝ) * ((M : ℝ) * energyEta etp 0 - energyRowSum etp M)) ^ d := by
      simp_rw [← Finset.mul_sum, show r / (M : ℝ) * (r / (M : ℝ)) = (r / (M : ℝ)) ^ 2 by ring]
      rw [sum_pi_sum_pi_prod (fun _ i j ↦ energyEte etp (torusCoord M i) (torusCoord M j)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        sum_sum_energyEte_torusCoord hetp hM]
    rw [hsumw, h1, h2, mul_pow, hd2]; field_simp; ring
  rw [excessEnergy_def, hper, hext]; ring

/-! ### 4. Discrete Fourier Spectrum of Canonical Periodic Energy -/

/-- Real cosine eigenvalue $\lambda_{\mathbf{f}} =
\prod_{k=1}^d \sum_{m=0}^{M-1} \eta(m/M) \cos(2\pi f_k m / M)$. -/
noncomputable def fourierEigenvalue (η : ℝ → ℝ) {d M : ℕ} (f : Fin d → Fin M) : ℝ :=
  ∏ k : Fin d, ∑ m : Fin M,
    η ((m : ℝ) / (M : ℝ)) * Real.cos (2 * Real.pi * (f k : ℝ) * (m : ℝ) / (M : ℝ))
theorem fourierEigenvalue_def (η : ℝ → ℝ) {d M : ℕ} (f : Fin d → Fin M) :
    fourierEigenvalue η f =
      ∏ k : Fin d, ∑ m : Fin M,
        η ((m : ℝ) / (M : ℝ)) * Real.cos (2 * Real.pi * (f k : ℝ) * (m : ℝ) / (M : ℝ)) := rfl

/-- Complex exponential eigenvalue $\lambda_{\mathbf{f}} =
\prod_{k=1}^d \sum_{m=0}^{M-1} \eta(m/M) \exp(2\pi i f_k m / M)$. -/
noncomputable def fourierEigenvalueC (η : ℝ → ℝ) {d M : ℕ} (f : Fin d → Fin M) : ℂ :=
  ∏ k : Fin d, ∑ m : Fin M, (η ((m : ℝ) / (M : ℝ)) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (f k : ℝ) * (m : ℝ) / (M : ℝ))
theorem fourierEigenvalueC_def (η : ℝ → ℝ) {d M : ℕ} (f : Fin d → Fin M) :
    fourierEigenvalueC η f = ∏ k : Fin d, ∑ m : Fin M, (η ((m : ℝ) / (M : ℝ)) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (f k : ℝ) * (m : ℝ) / (M : ℝ)) := rfl

private lemma sum_eta_mul_sin_eq_zero {η : ℝ → ℝ}
    (hη : ∀ s ∈ Set.Ioo (0 : ℝ) 1, η s = η (1 - s)) {M : ℕ} (hM : 1 ≤ M) (j : ℕ) :
    ∑ m : Fin M, η ((m : ℝ) / (M : ℝ)) * Real.sin (2 * Real.pi * (j : ℝ) * (m : ℝ) / (M : ℝ)) =
      0 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hneg : ∑ m : Fin M, η ((m : ℝ) / (M : ℝ)) *
        Real.sin (2 * Real.pi * (j : ℝ) * (m : ℝ) / (M : ℝ)) =
      ∑ m : Fin M, -(η ((m : ℝ) / (M : ℝ)) *
        Real.sin (2 * Real.pi * (j : ℝ) * (m : ℝ) / (M : ℝ))) := by
    refine Fintype.sum_equiv (finNegEquiv hM) _ _ fun m ↦ ?_
    rcases Nat.eq_zero_or_pos m.1 with h0 | hpos
    · simp [h0, finNegEquiv_zero hM h0]
    · have hm := m.isLt
      have hmem : (m : ℝ) / (M : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by exact_mod_cast hpos) hMpos, (div_lt_one hMpos).mpr (by exact_mod_cast hm)⟩
      rw [finNegEquiv_val hM m hpos,
        show ((M : ℝ) - (m : ℝ)) / (M : ℝ) = 1 - (m : ℝ) / (M : ℝ) by field_simp, ← hη _ hmem,
        show 2 * Real.pi * (j : ℝ) * ((M : ℝ) - (m : ℝ)) / (M : ℝ) =
          (j : ℝ) * (2 * Real.pi) - 2 * Real.pi * (j : ℝ) * (m : ℝ) / (M : ℝ) by field_simp,
        Real.sin_nat_mul_two_pi_sub]; ring
  rw [Finset.sum_neg_distrib] at hneg; linarith

/-- When $\eta(s) = \eta(1 - s)$ on $(0, 1)$, the complex Fourier eigenvalue equals the real
cosine eigenvalue. -/
theorem fourierEigenvalueC_eq_real {η : ℝ → ℝ}
    (hη : ∀ s ∈ Set.Ioo (0 : ℝ) 1, η s = η (1 - s)) {d M : ℕ} (hM : 1 ≤ M) (f : Fin d → Fin M) :
    fourierEigenvalueC η f = (fourierEigenvalue η f : ℂ) := by
  rw [fourierEigenvalueC_def, fourierEigenvalue_def, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [Complex.ofReal_sum]
  have hterm (m : Fin M) : (η ((m : ℝ) / (M : ℝ)) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (f k : ℝ) * (m : ℝ) / (M : ℝ)) =
      ((η ((m : ℝ) / (M : ℝ)) * Real.cos (2 * Real.pi * (f k : ℝ) * (m : ℝ) / (M : ℝ)) : ℝ) : ℂ) +
        ((η ((m : ℝ) / (M : ℝ)) * Real.sin (2 * Real.pi * (f k : ℝ) * (m : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
          Complex.I := by
    rw [show 2 * Real.pi * Complex.I * (f k : ℝ) * (m : ℝ) / (M : ℝ) =
      ((2 * Real.pi * (f k : ℝ) * (m : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]; push_cast; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
  rw [sum_eta_mul_sin_eq_zero hη hM (f k).1, Complex.ofReal_zero, zero_mul, add_zero]

private lemma exp_two_pi_I_div_eq_one_iff {M : ℕ} (hM : 1 ≤ M) (z : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (M : ℂ)) = 1 ↔ (M : ℤ) ∣ z := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hMC0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  let q : ℤ := z / (M : ℤ); let r : ℤ := z % (M : ℤ)
  have hqr : (M : ℤ) * q + r = z := Int.mul_ediv_add_emod z (M : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg z (by exact_mod_cast hM0)
  have hrM : r < (M : ℤ) := Int.emod_lt_of_pos z (by exact_mod_cast hM)
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (M : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (M : ℂ)) := by
    have hz : (2 : ℂ) * Real.pi * Complex.I * (z : ℂ) / (M : ℂ) =
        (q : ℂ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I * (r : ℂ) / (M : ℂ) := by
      rw [show (z : ℂ) = (M : ℂ) * (q : ℂ) + (r : ℂ) by exact_mod_cast hqr.symm]; field_simp
    rw [hz, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [hexp]; constructor
  · intro h1; have hre := congrArg Complex.re h1
    rw [show 2 * Real.pi * Complex.I * (r : ℂ) / (M : ℂ) =
      ((2 * Real.pi * (r : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hr_zero : r = 0 := by
      by_contra hrne
      have hα_pos : 0 < Real.pi * (r : ℝ) / (M : ℝ) := by
        have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_le_of_ne hr0 (Ne.symm hrne))
        positivity
      have hα_lt : Real.pi * (r : ℝ) / (M : ℝ) < Real.pi := by
        have hr_lt : (r : ℝ) < (M : ℝ) := by exact_mod_cast hrM
        rw [div_lt_iff₀ hMpos]; nlinarith [Real.pi_pos]
      have hsin := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
      have hcos : Real.cos (2 * Real.pi * (r : ℝ) / (M : ℝ)) =
          1 - 2 * Real.sin (Real.pi * (r : ℝ) / (M : ℝ)) ^ 2 := by
        rw [show 2 * Real.pi * (r : ℝ) / (M : ℝ) =
          2 * (Real.pi * (r : ℝ) / (M : ℝ)) by ring, Real.cos_two_mul_eq_one_sub]
      linarith [sq_pos_of_pos hsin]
    exact Int.dvd_of_emod_eq_zero hr_zero
  · intro hdvd; dsimp only [r]; rw [Int.emod_eq_zero_of_dvd hdvd]; simp

private lemma geom_sum_exp_two_pi_I {M : ℕ} (hM : 1 ≤ M) (z : ℤ) :
    (∑ j : Fin M, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (z : ℂ) / (M : ℂ))) =
      if (M : ℤ) ∣ z then (M : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (M : ℂ))
  have hpow (j : Fin M) :
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (z : ℂ) / (M : ℂ)) = ζ ^ j.1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ζ ^ j)]
  by_cases hdvd : (M : ℤ) ∣ z
  · have hζ : ζ = 1 := (exp_two_pi_I_div_eq_one_iff hM z).mpr hdvd; simp [hdvd, hζ]
  · have hζ : ζ ≠ 1 := fun h ↦ hdvd ((exp_two_pi_I_div_eq_one_iff hM z).mp h)
    have hζM : ζ ^ M = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]
      have hMC0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show (M : ℂ) * (2 * Real.pi * Complex.I * (z : ℂ) / (M : ℂ)) =
        (z : ℂ) * (2 * Real.pi * Complex.I) by field_simp, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul ζ M; rw [hζM, sub_self] at hgeom
    simp [hdvd, mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hζ)]

private lemma sum_fourier_orthog_1d {η : ℝ → ℝ}
    (hη : ∀ s ∈ Set.Ioo (0 : ℝ) 1, η s = η (1 - s)) {M : ℕ} (hM : 1 ≤ M) (a b : Fin M) :
    (∑ j : Fin M, (∑ m : Fin M, (η ((m : ℝ) / (M : ℝ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (m : ℂ) / (M : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((a : ℂ) - (b : ℂ)) / (M : ℂ))) =
      (M : ℂ) * (η |((a : ℝ) / (M : ℝ)) - ((b : ℝ) / (M : ℝ))| : ℂ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hexp (j m : Fin M) : (η ((m : ℝ) / (M : ℝ)) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (m : ℂ) / (M : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((a : ℂ) - (b : ℂ)) / (M : ℂ)) =
      (η ((m : ℝ) / (M : ℝ)) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) *
        (((m : ℤ) + (a : ℤ) - (b : ℤ) : ℤ) : ℂ) / (M : ℂ)) := by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [Finset.sum_mul, hexp]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, geom_sum_exp_two_pi_I hM]
  have ha := a.isLt; have hb := b.isLt
  rcases le_or_gt a.1 b.1 with hle | hgt
  · let m₀ : Fin M := ⟨b.1 - a.1, by omega⟩; rw [Finset.sum_eq_single m₀]
    · have hdvd : (M : ℤ) ∣ ((m₀ : ℤ) + (a : ℤ) - (b : ℤ)) := by
        rw [show (m₀ : ℤ) + (a : ℤ) - (b : ℤ) = 0 by
          change ((b.1 - a.1 : ℕ) : ℤ) + (a : ℤ) - (b : ℤ) = 0; zify [hle]; ring]
        exact dvd_zero _
      simp only [hdvd, ↓reduceIte]; rw [mul_comm]; congr 3
      have hleR : (a : ℝ) / (M : ℝ) ≤ (b : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle) hMpos.le
      rw [abs_of_nonpos (sub_nonpos.mpr hleR),
        show ((b.1 - a.1 : ℕ) : ℝ) / (M : ℝ) = ((b : ℝ) - (a : ℝ)) / (M : ℝ) by
          rw [Nat.cast_sub hle]]; ring
    · intro m _ hm; have hne : m.1 ≠ b.1 - a.1 := fun h ↦ hm (Fin.ext h)
      have hndvd : ¬ (M : ℤ) ∣ ((m : ℤ) + (a : ℤ) - (b : ℤ)) := by
        intro ⟨q, hq⟩; have := m.isLt; have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq; omega
      simp [hndvd]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · let m₀ : Fin M := ⟨M - (a.1 - b.1), by omega⟩; rw [Finset.sum_eq_single m₀]
    · have hdvd : (M : ℤ) ∣ ((m₀ : ℤ) + (a : ℤ) - (b : ℤ)) := by
        rw [show (m₀ : ℤ) + (a : ℤ) - (b : ℤ) = (M : ℤ) by
          change ((M - (a.1 - b.1) : ℕ) : ℤ) + (a : ℤ) - (b : ℤ) = (M : ℤ)
          zify [(by omega : a.1 - b.1 ≤ M), hgt.le]; ring]
      simp only [hdvd, ↓reduceIte]; rw [mul_comm]; congr 2
      have hmem : ((a.1 - b.1 : ℕ) : ℝ) / (M : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by exact_mod_cast Nat.sub_pos_of_lt hgt) hMpos,
          (div_lt_one hMpos).mpr (by exact_mod_cast (by omega : a.1 - b.1 < M))⟩
      have h1 : (m₀ : ℝ) / (M : ℝ) = 1 - ((a.1 - b.1 : ℕ) : ℝ) / (M : ℝ) := by
        change ((M - (a.1 - b.1) : ℕ) : ℝ) / (M : ℝ) = _; rw [Nat.cast_sub (by omega)]; field_simp
      have h2 : ((a.1 - b.1 : ℕ) : ℝ) / (M : ℝ) = |(a : ℝ) / (M : ℝ) - (b : ℝ) / (M : ℝ)| := by
        rw [Nat.cast_sub hgt.le, abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right
          (by exact_mod_cast hgt.le) hMpos.le)), sub_div]
      rw [h1, ← hη _ hmem, h2]
    · intro m _ hm; have hne : m.1 ≠ M - (a.1 - b.1) := fun h ↦ hm (Fin.ext h)
      have hndvd : ¬ (M : ℤ) ∣ ((m : ℤ) + (a : ℤ) - (b : ℤ)) := by
        intro ⟨q, hq⟩; have := m.isLt; have hq1 : q = 1 := by nlinarith
        rw [hq1, mul_one] at hq; omega
      simp [hndvd]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim

private lemma norm_sq_torusDFT {d M : ℕ} (hM : 1 ≤ M) (w : (Fin d → ℝ) → ℝ) (f : Fin d → Fin M) :
    (‖∑ x ∈ discretizedTorus d M, (w x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (f k : ℂ) * (x k : ℂ))‖ : ℂ) ^ 2 =
      ∑ a : Fin d → Fin M, ∑ b : Fin d → Fin M, (w (torusPoint M a) : ℂ) *
        (w (torusPoint M b) : ℂ) * ∏ k : Fin d,
          Complex.exp (2 * Real.pi * Complex.I * (f k : ℂ) *
            ((a k : ℂ) - (b k : ℂ)) / (M : ℂ)) := by
  let S : ℂ := ∑ x ∈ discretizedTorus d M, (w x : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (f k : ℂ) * (x k : ℂ))
  have hconj_S : star S = ∑ y ∈ discretizedTorus d M, (w y : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ k : Fin d, (f k : ℂ) * (y k : ℂ)) := by
    dsimp only [S]; rw [star_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
    rw [show (2 : ℂ) * Real.pi * Complex.I * ∑ k : Fin d, (f k : ℂ) * (y k : ℂ) =
      (((2 * Real.pi * ∑ k : Fin d, (f k : ℝ) * y k : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [← Complex.ofReal_pow, show ‖S‖ ^ 2 = Complex.normSq S from
    (Complex.normSq_eq_norm_sq S).symm, ← Complex.mul_conj, ← Complex.star_def, hconj_S]
  dsimp only [S]; simp_rw [sum_discretizedTorus hM]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hexp_prod :
      Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (f k : ℂ) * (torusPoint M a k : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ k : Fin d, (f k : ℂ) * (torusPoint M b k : ℂ)) =
        ∏ k : Fin d, Complex.exp (2 * Real.pi * Complex.I * (f k : ℂ) *
          ((a k : ℂ) - (b k : ℂ)) / (M : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_sum]; congr 1
    simp only [torusPoint_apply, torusCoord_apply]; push_cast
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← hexp_prod]; ring

/-- Discrete Fourier spectral diagonalization of canonical periodic energies:
$$E_{\mathcal{T}}^{\mathrm{per}}(w) = M^{-d} \sum_{\mathbf{f}} \lambda_{\mathbf{f}}
\left|\sum_{\mathbf{x} \in G} w(\mathbf{x}) \exp(2\pi i \mathbf{f} \cdot \mathbf{x})\right|^2.$$
-/
theorem periodicEnergy_canonicalEtp_eq_fourier {η : ℝ → ℝ}
    (hη : ∀ s ∈ Set.Ioo (0 : ℝ) 1, η s = η (1 - s))
    {d M : ℕ} (hM : 1 ≤ M) (w : (Fin d → ℝ) → ℝ) :
    periodicEnergy (canonicalEtp η) d M w = (M : ℝ) ^ (-(d : ℤ)) *
      ∑ f : Fin d → Fin M, fourierEigenvalue η f * ‖∑ x ∈ discretizedTorus d M,
        (w x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (f k : ℝ) * x k)‖ ^ 2 := by
  have hMC0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.ofReal_inj]; push_cast
  simp_rw [← fourierEigenvalueC_eq_real hη hM, norm_sq_torusDFT hM, fourierEigenvalueC_def]
  push_cast
  have hprod_f (a b : Fin d → Fin M) :
      ∑ f : Fin d → Fin M, ∏ k : Fin d, (∑ m : Fin M, (η ((m : ℝ) / (M : ℝ)) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (f k : ℂ) * (m : ℂ) / (M : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (f k : ℂ) * ((a k : ℂ) - (b k : ℂ)) / (M : ℂ)) =
        (M : ℂ) ^ d * (etpVec (canonicalEtp η) (torusPoint M a) (torusPoint M b) : ℂ) := by
    rw [← Fintype.prod_sum (fun (k : Fin d) (fk : Fin M) ↦ (∑ m : Fin M,
      (η ((m : ℝ) / (M : ℝ)) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (fk : ℂ) * (m : ℂ) /
        (M : ℂ))) * Complex.exp (2 * Real.pi * Complex.I * (fk : ℂ) * ((a k : ℂ) - (b k : ℂ)) /
          (M : ℂ)))]
    simp_rw [fun k ↦ sum_fourier_orthog_1d hη hM (a k) (b k), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; simp only [etpVec_apply, canonicalEtp_apply, torusPoint_apply, torusCoord_apply]
    push_cast; rfl
  have hsum :
      ∑ f : Fin d → Fin M, (∏ k : Fin d, ∑ m : Fin M, (η ((m : ℝ) / (M : ℝ)) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (f k : ℂ) * (m : ℂ) / (M : ℂ))) *
          ∑ a : Fin d → Fin M, ∑ b : Fin d → Fin M, (w (torusPoint M a) : ℂ) *
            (w (torusPoint M b) : ℂ) * ∏ k : Fin d, Complex.exp (2 * Real.pi * Complex.I *
              (f k : ℂ) * ((a k : ℂ) - (b k : ℂ)) / (M : ℂ)) =
        (M : ℂ) ^ d * (periodicEnergy (canonicalEtp η) d M w : ℂ) := by
    calc _ = ∑ f : Fin d → Fin M, ∑ a : Fin d → Fin M, ∑ b : Fin d → Fin M,
          (w (torusPoint M a) : ℂ) * (w (torusPoint M b) : ℂ) * ∏ k : Fin d,
            (∑ m : Fin M, (η ((m : ℝ) / (M : ℝ)) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
                (f k : ℂ) * (m : ℂ) / (M : ℂ))) * Complex.exp (2 * Real.pi * Complex.I *
                  (f k : ℂ) * ((a k : ℂ) - (b k : ℂ)) / (M : ℂ)) := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [mul_left_comm, ← Finset.prod_mul_distrib]
      _ = ∑ a : Fin d → Fin M, ∑ b : Fin d → Fin M, (w (torusPoint M a) : ℂ) *
          (w (torusPoint M b) : ℂ) * ∑ f : Fin d → Fin M, ∏ k : Fin d,
            (∑ m : Fin M, (η ((m : ℝ) / (M : ℝ)) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
                (f k : ℂ) * (m : ℂ) / (M : ℂ))) * Complex.exp (2 * Real.pi * Complex.I *
                  (f k : ℂ) * ((a k : ℂ) - (b k : ℂ)) / (M : ℂ)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.mul_sum]
      _ = _ := by
          simp_rw [hprod_f, periodicEnergy_def, sum_discretizedTorus hM]; push_cast
          simp_rw [← mul_assoc, mul_comm _ ((M : ℂ) ^ d), mul_assoc, ← Finset.mul_sum]
  rw [hsum, ← mul_assoc, show ((M : ℂ) ^ (-(d : ℤ))) * (M : ℂ) ^ d = 1 by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero d hMC0)], one_mul]

end Papers.arxiv_2502_20828
