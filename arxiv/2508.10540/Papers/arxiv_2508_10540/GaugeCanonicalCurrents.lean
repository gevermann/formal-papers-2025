module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Barros e Sá, "Improper currents in
   theories with local invariance", arXiv:2508.10540 (v1), https://arxiv.org/abs/2508.10540.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10540.CanonicalCurrents
public import Papers.arxiv_2508_10540.CurrentJetExpansion
public import Papers.arxiv_2508_10540.GaugeMetricCouplings
public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.NoetherTheorems
public import Papers.arxiv_2508_10540.VariationalCalculus
public import Papers.arxiv_2508_10540.VariationalJet

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Section 5 (Part Ia): Non-Abelian Gauge Lowest-Order Current and Canonical Limit

Formalizes the explicit lowest-order current `j_a^{\mu_1}` for non-abelian gauge theories coupled to
matter fields (repaired Eq. `\eqref{labo1}`, `main.tex:288`) and its reduction at `A_\mu^a = 0` to
the canonical current of the globally invariant matter theory (`main.tex:298, 311`) from Section 5
of Nuno Barros e Sá, *"Improper currents in theories with local invariance"* (`arXiv:2508.10540v1`),
under standard Lean axioms.

## Main Definitions and Theorems

* `gaugeMatterConfig`, `gaugeMatterSymCoeff`, `localSymmetryVariation_gaugeMatterSymCoeff_gauge`,
  `localSymmetryVariation_gaugeMatterSymCoeff_matter`: unified field configuration and symmetry
  variation coefficients for non-abelian gauge fields coupled to matter.
* `gauge_lowest_order_current_eq`: derives `j_a^{\mu_1}` directly from `fullNoetherJetCoeff`,
  repairing `C^{abc} \mapsto C^{bca}` and `A_\mu^c \mapsto A_\nu^c` in `\eqref{labo1}`.
* `gauge_lowest_order_current_at_zero`: proves that setting `A_\mu^a = 0` leaves the canonical
  current of `L_m|_{A = 0}`.

Source discrepancies: `gauge_lowest_order_current_eq` repairs `C^{abc} \mapsto C^{bca}` and
`A_\mu^c \mapsto A_\nu^c` in `\eqref{labo1}` (`main.tex:288`); see `GaugeCurrentErrata` for
compiling counterexamples to both printed typos.
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open MeasureTheory Topology Filter
open scoped ContDiff

private theorem sum_fin_two_add {n : ℕ} (F : Fin (n + 2) → ℝ) :
    (∑ k : Fin (n + 2), F k) = F 0 + F 1 + ∑ k : Fin n, F k.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h1 : F (0 : Fin (n + 1)).succ = F 1 := by congr 1
  rw [h1, ← add_assoc]

private theorem sum_fin_max_one_add {m : ℕ} (F : Fin (max 1 m + 1) → ℝ) :
    (∑ k : Fin (max 1 m + 1), F k) =
      F ⟨0, by omega⟩ + F ⟨1, by omega⟩ +
        ∑ k : Fin (max 1 m - 1), F ⟨k.1 + 2, by omega⟩ := by
  have h1 : max 1 m + 1 = (max 1 m - 1) + 2 := by omega
  rw [Fintype.sum_equiv (finCongr h1) _ (fun k ↦ F (finCongr h1.symm k))
      (fun k ↦ congrArg F (Equiv.symm_apply_apply (finCongr h1) k).symm),
    sum_fin_two_add]
  have hz : finCongr h1.symm 0 = (⟨0, by omega⟩ : Fin (max 1 m + 1)) := by ext; simp
  have ho : finCongr h1.symm 1 = (⟨1, by omega⟩ : Fin (max 1 m + 1)) := by
    ext; simp [Nat.mod_eq_of_lt (by omega : 1 < max 1 m - 1 + 2)]
  rw [hz, ho]
  congr 1

private theorem sum_fin_val_zero {D M : ℕ} {k : Fin M} (hk : k.1 = 0)
    (F : (Fin k.1 → Fin D) → ℝ) :
    (∑ μ : Fin k.1 → Fin D, F μ) = F (Fin.elim0 ∘ finCongr hk) := by
  have heq : ∀ μ : Fin k.1 → Fin D, μ = Fin.elim0 ∘ finCongr hk := fun μ ↦
    funext fun i ↦ absurd i.2 (by omega)
  exact Finset.sum_eq_single (Fin.elim0 ∘ finCongr hk) (fun μ _ hne ↦ absurd (heq μ) hne)
    (fun h ↦ absurd (Finset.mem_univ _) h)

private theorem sum_fin_val_one {D M : ℕ} {k : Fin M} (hk : k.1 = 1)
    (F : (Fin k.1 → Fin D) → ℝ) :
    (∑ μ : Fin k.1 → Fin D, F μ) = ∑ ν : Fin D, F ((fun _ : Fin 1 ↦ ν) ∘ finCongr hk) := by
  let e : Fin D ≃ (Fin k.1 → Fin D) :=
    ⟨fun ν ↦ (fun _ : Fin 1 ↦ ν) ∘ finCongr hk, fun μ ↦ μ ⟨0, by omega⟩,
      fun _ ↦ rfl, fun μ ↦ funext fun i ↦ congrArg μ (Fin.ext (by have := i.2; omega))⟩
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-- Flattens gauge fields `A_ν^b` (`b : Fin A`, `ν : Fin D`) and matter fields `φ_I` (`I : Fin N_m`)
into a single `Fin (A * D + N_m)` field configuration via `finProdFinEquiv`. -/
def gaugeMatterConfig {D N_m A : ℕ}
    (A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (φ_m : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ) :
    Fin (A * D + N_m) → EuclideanSpace ℝ (Fin D) → ℝ :=
  Fin.append (fun idx ↦ let p := finProdFinEquiv.symm idx; A_field p.1 p.2) φ_m

/-- Gauge component evaluation for `gaugeMatterConfig`. -/
@[simp]
theorem gaugeMatterConfig_gauge {D N_m A : ℕ}
    (A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (φ_m : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ) (b : Fin A) (ν : Fin D) :
    gaugeMatterConfig A_field φ_m (Fin.castAdd N_m (finProdFinEquiv (b, ν))) = A_field b ν := by
  dsimp only [gaugeMatterConfig]
  rw [Fin.append_left, Equiv.symm_apply_apply]

/-- Matter component evaluation for `gaugeMatterConfig`. -/
@[simp]
theorem gaugeMatterConfig_matter {D N_m A : ℕ}
    (A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (φ_m : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ) (I : Fin N_m) :
    gaugeMatterConfig A_field φ_m (Fin.natAdd (A * D) I) = φ_m I := by
  simp [gaugeMatterConfig, Fin.append_right]

/-- `gaugeMatterConfig` is `C^∞` for smooth `A_field` and `φ_m`. -/
theorem contDiff_top_gaugeMatterConfig {D N_m A : ℕ}
    {A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {φ_m : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ}
    (hA : ∀ b ν, ContDiff ℝ ∞ (A_field b ν)) (hφ : ∀ I, ContDiff ℝ ∞ (φ_m I))
    (K : Fin (A * D + N_m)) : ContDiff ℝ ∞ (gaugeMatterConfig A_field φ_m K) :=
  Fin.addCases (fun idx ↦ by
    simpa [gaugeMatterConfig, Fin.append_left] using
      hA (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
    (fun I ↦ by simpa [gaugeMatterConfig, Fin.append_right] using hφ I) K

/-- Unified local symmetry variation coefficients `f` for a non-abelian gauge field `A_ν^b`
(`δA_ν^b = D_ν ε^b = ∂_ν ε^b + g ∑_{c,a} C^{bca} A_ν^c ε^a`) coupled to matter fields `φ_I`
with matter coefficients `f_m`. -/
noncomputable def gaugeMatterSymCoeff {D N_m A m : ℕ} (g_coup : ℝ)
    (C : Fin A → Fin A → Fin A → ℝ) (A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (f_m : SymCoeff D N_m A m) : SymCoeff D (A * D + N_m) A (max 1 m) :=
  Fin.addCases
    (fun idx a k μ x ↦
      let p := finProdFinEquiv.symm idx
      if k.1 = 0 then g_coup * ∑ c : Fin A, C p.1 c a * A_field c p.2 x
      else if hk1 : k.1 = 1 then
        if a = p.1 ∧ μ ⟨0, by omega⟩ = p.2 then 1 else 0
      else 0)
    (fun I a k μ x ↦ if hk : k.1 < m + 1 then f_m I a ⟨k.1, hk⟩ μ x else 0)

/-- `gaugeMatterSymCoeff` is totally symmetric whenever `f_m` is totally symmetric. -/
theorem isTotallySymmetric_gaugeMatterSymCoeff {D N_m A m : ℕ} (g_coup : ℝ)
    (C : Fin A → Fin A → Fin A → ℝ) (A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    {f_m : SymCoeff D N_m A m}
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f_m I a k α x))
    (K : Fin (A * D + N_m)) (a : Fin A) (k : Fin (max 1 m + 1))
    (x : EuclideanSpace ℝ (Fin D)) :
    IsTotallySymmetric (fun α ↦ gaugeMatterSymCoeff g_coup C A_field f_m K a k α x) := by
  refine Fin.addCases (fun idx ↦ ?_) (fun I ↦ ?_) K
  · intro σ α; simp only [gaugeMatterSymCoeff, Fin.addCases_left]
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte]
    · by_cases hk1 : k.1 = 1
      · have hne : k.1 ≠ 0 := hk0
        simp only [hne, ↓reduceIte]
        simp only [hk1, ↓reduceDIte]
        have hperm : ∀ i : Fin k.1, α (σ i) = α i := fun i ↦ by
          have hsub : Subsingleton (Fin k.1) :=
            ⟨fun u v ↦ Fin.ext (by have hu := u.2; have hv := v.2; omega)⟩
          exact congrArg α (Subsingleton.elim (σ i) i)
        simp [hperm]
      · simp only [hk0, hk1, ↓reduceIte, ↓reduceDIte]
  · intro σ α; simp only [gaugeMatterSymCoeff, Fin.addCases_right]
    split_ifs with hk
    · exact hf_sym I a ⟨k.1, hk⟩ x σ α
    · rfl

/-- `gaugeMatterSymCoeff` is `C^∞` for smooth `A_field` and `f_m`. -/
theorem contDiff_top_gaugeMatterSymCoeff {D N_m A m : ℕ} (g_coup : ℝ)
    (C : Fin A → Fin A → Fin A → ℝ)
    {A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {f_m : SymCoeff D N_m A m}
    (hA : ∀ b ν, ContDiff ℝ ∞ (A_field b ν)) (hf : ∀ I a k μ, ContDiff ℝ ∞ (f_m I a k μ))
    (K : Fin (A * D + N_m)) (a : Fin A) (k : Fin (max 1 m + 1)) (μ : Fin k.1 → Fin D) :
    ContDiff ℝ ∞ (gaugeMatterSymCoeff g_coup C A_field f_m K a k μ) := by
  refine Fin.addCases (fun idx ↦ ?_) (fun I ↦ ?_) K
  · by_cases hk0 : k.1 = 0
    · simp only [gaugeMatterSymCoeff, Fin.addCases_left, hk0, ↓reduceIte]
      exact contDiff_const.mul <| ContDiff.sum fun c _ ↦
        contDiff_const.mul (hA c (finProdFinEquiv.symm idx).2)
    · by_cases hk1 : k.1 = 1
      · simp only [gaugeMatterSymCoeff, Fin.addCases_left, hk0, ↓reduceIte]
        simp only [hk1, ↓reduceDIte]
        exact contDiff_const
      · simp only [gaugeMatterSymCoeff, Fin.addCases_left, hk0, hk1, ↓reduceIte, ↓reduceDIte]
        exact contDiff_const
  · simp only [gaugeMatterSymCoeff, Fin.addCases_right]
    split_ifs with hk
    · exact hf I a ⟨k.1, hk⟩ μ
    · exact contDiff_const

/-- Evaluating `localSymmetryVariation` on a gauge component of `gaugeMatterSymCoeff` yields
the gauge covariant derivative `gaugeCovariantDeriv g_coup C A_field ε ν b x` (`\eqref{labu}`). -/
theorem localSymmetryVariation_gaugeMatterSymCoeff_gauge {D N_m A m : ℕ} (g_coup : ℝ)
    (C : Fin A → Fin A → Fin A → ℝ) (A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (f_m : SymCoeff D N_m A m) (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ)
    (b : Fin A) (ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    localSymmetryVariation (gaugeMatterSymCoeff g_coup C A_field f_m) ε
        (Fin.castAdd N_m (finProdFinEquiv (b, ν))) x =
      gaugeCovariantDeriv g_coup C A_field ε ν b x := by
  rw [localSymmetryVariation_apply]
  have hterm : ∀ a : Fin A, (∑ k : Fin (max 1 m + 1), ∑ μ : Fin k.1 → Fin D,
        gaugeMatterSymCoeff g_coup C A_field f_m
          (Fin.castAdd N_m (finProdFinEquiv (b, ν))) a k μ x *
          iteratedPartial μ (ε a) x) =
      (g_coup * ∑ c : Fin A, C b c a * A_field c ν x) * ε a x +
        if a = b then partialDeriv ν (ε a) x else 0 := fun a ↦ by
    rw [sum_fin_max_one_add]
    have h0 : (∑ μ : Fin (⟨0, by omega⟩ : Fin (max 1 m + 1)).1 → Fin D,
          gaugeMatterSymCoeff g_coup C A_field f_m
            (Fin.castAdd N_m (finProdFinEquiv (b, ν))) a ⟨0, by omega⟩ μ x *
            iteratedPartial μ (ε a) x) =
        (g_coup * ∑ c : Fin A, C b c a * A_field c ν x) * ε a x := by
      rw [sum_fin_val_zero (rfl : (⟨0, by omega⟩ : Fin (max 1 m + 1)).1 = 0),
        iteratedPartial_of_val_zero (rfl : (⟨0, by omega⟩ : Fin (max 1 m + 1)).1 = 0)]
      dsimp only [gaugeMatterSymCoeff]
      rw [Fin.addCases_left, Equiv.symm_apply_apply]
      rfl
    have h1 : (∑ μ : Fin (⟨1, by omega⟩ : Fin (max 1 m + 1)).1 → Fin D,
          gaugeMatterSymCoeff g_coup C A_field f_m
            (Fin.castAdd N_m (finProdFinEquiv (b, ν))) a ⟨1, by omega⟩ μ x *
            iteratedPartial μ (ε a) x) =
        if a = b then partialDeriv ν (ε a) x else 0 := by
      rw [sum_fin_val_one (rfl : (⟨1, by omega⟩ : Fin (max 1 m + 1)).1 = 1)]
      have hsub : ∀ μ : Fin D,
          gaugeMatterSymCoeff g_coup C A_field f_m
              (Fin.castAdd N_m (finProdFinEquiv (b, ν))) a ⟨1, by omega⟩
              ((fun _ : Fin 1 ↦ μ) ∘ finCongr rfl) x *
            iteratedPartial ((fun _ : Fin 1 ↦ μ) ∘ finCongr rfl) (ε a) x =
          if a = b ∧ μ = ν then partialDeriv ν (ε a) x else 0 := fun μ ↦ by
        rw [iteratedPartial_of_val_one (rfl : (⟨1, by omega⟩ : Fin (max 1 m + 1)).1 = 1) μ]
        dsimp only [gaugeMatterSymCoeff]
        rw [Fin.addCases_left, Equiv.symm_apply_apply]
        simp only [Nat.one_ne_zero, ↓reduceIte, ↓reduceDIte, Function.comp_apply]
        by_cases hcond : a = b ∧ μ = ν
        · rcases hcond with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte, one_mul]
        · simp only [hcond, ↓reduceIte, zero_mul]
      simp_rw [hsub]
      by_cases hab : a = b
      · simp only [hab, true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
      · simp only [hab, false_and, ↓reduceIte, Finset.sum_const_zero]
    have htail : (∑ k : Fin (max 1 m - 1), ∑ μ : Fin (⟨k.1 + 2, by omega⟩ :
            Fin (max 1 m + 1)).1 → Fin D,
          gaugeMatterSymCoeff g_coup C A_field f_m
            (Fin.castAdd N_m (finProdFinEquiv (b, ν))) a ⟨k.1 + 2, by omega⟩ μ x *
            iteratedPartial μ (ε a) x) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun μ _ ↦ by
        dsimp only [gaugeMatterSymCoeff]
        rw [Fin.addCases_left]
        simp only [show k.1 + 2 ≠ 0 from by omega, show k.1 + 2 ≠ 1 from by omega,
          ↓reduceIte, ↓reduceDIte, zero_mul]
    rw [h0, h1, htail, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, gaugeCovariantDeriv_apply]
  rw [add_comm]; congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Evaluating `localSymmetryVariation` on a matter component of `gaugeMatterSymCoeff` recovers
`localSymmetryVariation f_m ε I x`. -/
theorem localSymmetryVariation_gaugeMatterSymCoeff_matter {D N_m A m : ℕ} (g_coup : ℝ)
    (C : Fin A → Fin A → Fin A → ℝ) (A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (f_m : SymCoeff D N_m A m) (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ)
    (I : Fin N_m) (x : EuclideanSpace ℝ (Fin D)) :
    localSymmetryVariation (gaugeMatterSymCoeff g_coup C A_field f_m) ε (Fin.natAdd (A * D) I) x =
      localSymmetryVariation f_m ε I x := by
  simp only [localSymmetryVariation_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let F : ℕ → ℝ := fun k ↦ if hk : k < m + 1 then
    ∑ μ : Fin k → Fin D, f_m I a ⟨k, hk⟩ μ x * iteratedPartial μ (ε a) x else 0
  have hL : (∑ k : Fin (max 1 m + 1), ∑ μ : Fin k.1 → Fin D,
        gaugeMatterSymCoeff g_coup C A_field f_m (Fin.natAdd (A * D) I) a k μ x *
          iteratedPartial μ (ε a) x) = ∑ k ∈ Finset.range (max 1 m + 1), F k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [gaugeMatterSymCoeff, Fin.addCases_right]
    dsimp only [F]
    by_cases hk : k.1 < m + 1
    · simp only [hk, ↓reduceDIte]
    · simp only [hk, ↓reduceDIte]
      exact Finset.sum_eq_zero fun μ _ ↦ zero_mul _
  have hR : (∑ k : Fin (m + 1), ∑ μ : Fin k.1 → Fin D,
        f_m I a k μ x * iteratedPartial μ (ε a) x) = ∑ k ∈ Finset.range (m + 1), F k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [F]; simp only [k.2, ↓reduceDIte]
  rw [hL, hR]
  exact (Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ max 1 m + 1)) fun k _ hk ↦ by
    dsimp only [F]
    simp only [show ¬(k < m + 1) from fun h ↦ hk (Finset.mem_range.mpr h), ↓reduceDIte]).symm

private theorem gaugeMatterSymCoeff_gauge_zero {D N_m A m : ℕ} (g_coup : ℝ)
    (C : Fin A → Fin A → Fin A → ℝ) (A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (f_m : SymCoeff D N_m A m) (idx : Fin (A * D)) (a : Fin A) :
    gaugeMatterSymCoeff g_coup C A_field f_m (Fin.castAdd N_m idx) a 0 Fin.elim0 =
      fun z ↦ g_coup * ∑ c : Fin A,
        C (finProdFinEquiv.symm idx).1 c a * A_field c (finProdFinEquiv.symm idx).2 z := by
  ext z; simp [gaugeMatterSymCoeff]

private theorem gaugeMatterSymCoeff_matter_zero {D N_m A m : ℕ} (g_coup : ℝ)
    (C : Fin A → Fin A → Fin A → ℝ) (A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (f_m : SymCoeff D N_m A m) (I : Fin N_m) (a : Fin A) :
    gaugeMatterSymCoeff g_coup C A_field f_m (Fin.natAdd (A * D) I) a 0 Fin.elim0 =
      f_m I a 0 Fin.elim0 := by
  ext z; simp [gaugeMatterSymCoeff]

/-- **Non-Abelian Gauge Lowest-Order Current (`\eqref{labo1}`, repaired)**:
derives the exact lowest-order coefficient `j_a^{\mu_1}` directly from `bVertJetCoeff` and
`kCoeff`, repairing the two printed typos in `\eqref{labo1}` (`C^{abc} \mapsto C^{bca}` and
`A_\mu^c \mapsto A_\nu^c`). -/
theorem gauge_lowest_order_current_eq {D N_m A m n : ℕ} (g_coup : ℝ)
    (C : Fin A → Fin A → Fin A → ℝ)
    {A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_m : JetFiber D (A * D + N_m) (n + 1) → ℝ}
    {φ_m : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ}
    (hLm : ContDiff ℝ ∞ L_m) (hA : ∀ b ν, ContDiff ℝ ∞ (A_field b ν))
    (hφ : ∀ I, ContDiff ℝ ∞ (φ_m I))
    (f_m : SymCoeff D N_m A m) (kCoeff : CurrentCoeff D A (max 1 m + n)) (a : Fin A) (μ₁ : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    fullNoetherJetCoeff L_m (gaugeMatterConfig A_field φ_m)
        (gaugeMatterSymCoeff g_coup C A_field f_m) 0 kCoeff a 0 (fun _ ↦ μ₁) x =
      (g_coup * ∑ b : Fin A, ∑ c : Fin A, C b c a * ∑ ν : Fin D,
        ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
          (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
            ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
              iteratedPartial β (fun y ↦
                lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv (b, ν)))
                  ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                  ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                    have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                    change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                  (jetProlongation (gaugeMatterConfig A_field φ_m) y) *
                iteratedPartial γ (A_field c ν) y) x) +
      (∑ I : Fin N_m, ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
          ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
            iteratedPartial β (fun y ↦
              lagrangianJetPartial L_m (Fin.natAdd (A * D) I)
                ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                  have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                  change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                (jetProlongation (gaugeMatterConfig A_field φ_m) y) *
              iteratedPartial γ (f_m I a 0 Fin.elim0) y) x) +
      kCoeff a 0 (fun _ ↦ μ₁) x := by
  have hcfg_cd : ∀ K, ContDiff ℝ ∞ (gaugeMatterConfig A_field φ_m K) :=
    contDiff_top_gaugeMatterConfig hA hφ
  rw [fullNoetherJetCoeff_zero_eq]
  simp only [Pi.zero_apply, mul_zero, sub_zero]
  congr 1
  rw [Fin.sum_univ_add]
  congr 1
  · simp_rw [gaugeMatterSymCoeff_gauge_zero]
    rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin A × Fin D ↦
        ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
          (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
            ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
              iteratedPartial β (fun y ↦
                lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv p))
                  ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                  ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                    have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                    change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                  (jetProlongation (gaugeMatterConfig A_field φ_m) y) *
                iteratedPartial γ (fun z ↦ g_coup * ∑ c : Fin A, C p.1 c a * A_field c p.2 z)
                  y) x) (fun idx ↦ by dsimp only; rw [Equiv.apply_symm_apply])]
    rw [Fintype.sum_prod_type]
    have hpull : ∀ (b : Fin A) (ν : Fin D),
        (∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
          (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
            ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
              iteratedPartial β (fun y ↦
                lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv (b, ν)))
                  ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                  ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                    have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                    change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                  (jetProlongation (gaugeMatterConfig A_field φ_m) y) *
                iteratedPartial γ (fun z ↦ g_coup * ∑ c : Fin A, C b c a * A_field c ν z)
                  y) x) =
        g_coup * ∑ c : Fin A, C b c a *
          ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
            (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
              ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
                iteratedPartial β (fun y ↦
                  lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv (b, ν)))
                    ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                    ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                      have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                      change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                    (jetProlongation (gaugeMatterConfig A_field φ_m) y) *
                  iteratedPartial γ (A_field c ν) y) x := fun b ν ↦ by
      have hinner : ∀ (j : Fin (n + 1)) (i : Fin (j.1 + 1))
          (β : Fin i.1 → Fin D) (γ : Fin (j.1 - i.1) → Fin D),
          iteratedPartial β (fun y ↦
            lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv (b, ν)))
              ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
              ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
              (jetProlongation (gaugeMatterConfig A_field φ_m) y) *
            iteratedPartial γ (fun z ↦ g_coup * ∑ c : Fin A, C b c a * A_field c ν z) y) x =
          g_coup * ∑ c : Fin A, C b c a * iteratedPartial β (fun y ↦
            lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv (b, ν)))
              ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
              ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
              (jetProlongation (gaugeMatterConfig A_field φ_m) y) *
            iteratedPartial γ (A_field c ν) y) x := fun j i β γ ↦ by
        have hLp_cd : ContDiff ℝ ∞ (fun y ↦
            lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv (b, ν)))
              ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
              ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
              (jetProlongation (gaugeMatterConfig A_field φ_m) y)) :=
          contDiff_top_lagrangianJetPartial_comp hLm hcfg_cd _ _ _
        have hlin : (fun y ↦ lagrangianJetPartial L_m
              (Fin.castAdd N_m (finProdFinEquiv (b, ν))) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
              ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
              (jetProlongation (gaugeMatterConfig A_field φ_m) y) *
            iteratedPartial γ (fun z ↦ g_coup * ∑ c : Fin A, C b c a * A_field c ν z) y) =
            fun y ↦ g_coup * ∑ c : Fin A, C b c a * (lagrangianJetPartial L_m
              (Fin.castAdd N_m (finProdFinEquiv (b, ν))) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
              ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
              (jetProlongation (gaugeMatterConfig A_field φ_m) y) *
              iteratedPartial γ (A_field c ν) y) := by
          ext y
          rw [iteratedPartial_const_mul γ g_coup _ y,
            iteratedPartial_sum γ Finset.univ (fun c _ ↦ contDiff_const.mul (hA c ν)) y]
          simp_rw [iteratedPartial_const_mul γ _ _ y, Finset.mul_sum]
          ring_nf
        rw [hlin, iteratedPartial_const_mul β g_coup _ x,
          iteratedPartial_sum β Finset.univ (fun c _ ↦
            contDiff_const.mul (hLp_cd.mul (contDiff_top_iteratedPartial γ (hA c ν)))) x]
        congr 1; exact Finset.sum_congr rfl fun c _ ↦ iteratedPartial_const_mul β _ _ x
      simp_rw [hinner]
      have hpull_ji : ∀ (j : Fin (n + 1)) (i : Fin (j.1 + 1)),
          (∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
            g_coup * ∑ c : Fin A, C b c a * iteratedPartial β (fun y ↦
              lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv (b, ν)))
                ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                  have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                  change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                (jetProlongation (gaugeMatterConfig A_field φ_m) y) *
              iteratedPartial γ (A_field c ν) y) x) =
          g_coup * ∑ c : Fin A, C b c a * ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
            iteratedPartial β (fun y ↦
              lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv (b, ν)))
                ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                  have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                  change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                (jetProlongation (gaugeMatterConfig A_field φ_m) y) *
              iteratedPartial γ (A_field c ν) y) x := fun j i ↦ by
        simp_rw [← Finset.mul_sum]; congr 1
        have h1 : ∀ β : Fin i.1 → Fin D,
            (∑ γ : Fin (j.1 - i.1) → Fin D, ∑ c : Fin A, C b c a *
              iteratedPartial β (fun y ↦
                lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv (b, ν)))
                  ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                  ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                    have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                    change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                  (jetProlongation (gaugeMatterConfig A_field φ_m) y) *
                iteratedPartial γ (A_field c ν) y) x) =
            ∑ c : Fin A, C b c a * ∑ γ : Fin (j.1 - i.1) → Fin D,
              iteratedPartial β (fun y ↦
                lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv (b, ν)))
                  ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                  ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                    have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                    change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                  (jetProlongation (gaugeMatterConfig A_field φ_m) y) *
                iteratedPartial γ (A_field c ν) y) x := fun β ↦ by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ ↦ (Finset.mul_sum _ _ _).symm
        simp_rw [h1]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ ↦ (Finset.mul_sum _ _ _).symm
      simp_rw [hpull_ji, mul_left_comm _ g_coup, ← Finset.mul_sum]
      congr 1
      have h2 : ∀ j : Fin (n + 1),
          (∑ i : Fin (j.1 + 1), (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
            ∑ c : Fin A, C b c a * ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
              iteratedPartial β (fun y ↦
                lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv (b, ν)))
                  ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                  ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                    have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                    change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                  (jetProlongation (gaugeMatterConfig A_field φ_m) y) *
                iteratedPartial γ (A_field c ν) y) x) =
          ∑ c : Fin A, C b c a * ∑ i : Fin (j.1 + 1),
            (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
              ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
                iteratedPartial β (fun y ↦
                  lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv (b, ν)))
                    ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                    ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                      have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                      change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                    (jetProlongation (gaugeMatterConfig A_field φ_m) y) *
                  iteratedPartial γ (A_field c ν) y) x := fun j ↦ by
        have h2a : ∀ i : Fin (j.1 + 1),
            ((-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
              ∑ c : Fin A, C b c a * ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
                iteratedPartial β (fun y ↦
                  lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv (b, ν)))
                    ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                    ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                      have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                      change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                    (jetProlongation (gaugeMatterConfig A_field φ_m) y) *
                  iteratedPartial γ (A_field c ν) y) x) =
            ∑ c : Fin A, C b c a *
              ((-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
                ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
                  iteratedPartial β (fun y ↦
                    lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv (b, ν)))
                      ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                      ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                        have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                        change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                      (jetProlongation (gaugeMatterConfig A_field φ_m) y) *
                    iteratedPartial γ (A_field c ν) y) x) := fun i ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ ↦ by ring
        simp_rw [h2a]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ ↦ (Finset.mul_sum _ _ _).symm
      simp_rw [h2]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [hpull, ← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [← Finset.mul_sum]
  · simp_rw [gaugeMatterSymCoeff_matter_zero]

/-- **Canonical Current in Gauge Theory (`main.tex:298`)**: setting `A_μ^a = 0` annihilates the
gauge-field sum and reduces `j_a^{\mu_1}` to the canonical current of the globally invariant
matter theory `L_m|_{A = 0}`. -/
theorem gauge_lowest_order_current_at_zero {D N_m A m n : ℕ} (g_coup : ℝ)
    (C : Fin A → Fin A → Fin A → ℝ)
    {L_m : JetFiber D (A * D + N_m) (n + 1) → ℝ} (hLm : ContDiff ℝ ∞ L_m)
    (φ_m : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ) (f_m : SymCoeff D N_m A m)
    (kCoeff : CurrentCoeff D A (max 1 m + n)) (a : Fin A) (μ₁ : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    fullNoetherJetCoeff L_m (gaugeMatterConfig (fun _ _ _ ↦ 0) φ_m)
        (gaugeMatterSymCoeff g_coup C (fun _ _ _ ↦ 0) f_m) 0 kCoeff a 0 (fun _ ↦ μ₁) x =
      bVertJetCoeff (restrictMatterLagrangian L_m (constFieldJet 0)) φ_m f_m a 0 (fun _ ↦ μ₁) x +
        kCoeff a 0 (fun _ ↦ μ₁) x := by
  rw [fullNoetherJetCoeff_zero_eq]
  simp only [Pi.zero_apply, mul_zero, sub_zero]
  congr 1
  rw [Fin.sum_univ_add]
  have hzero_gauge :
      (∑ I : Fin (A * D), ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
          ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
            iteratedPartial β (fun y ↦
              lagrangianJetPartial L_m (Fin.castAdd N_m I) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                  have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                  change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                (jetProlongation (gaugeMatterConfig (fun _ _ _ ↦ 0) φ_m) y) *
              iteratedPartial γ (gaugeMatterSymCoeff g_coup C (fun _ _ _ ↦ 0) f_m
                (Fin.castAdd N_m I) a 0 Fin.elim0) y) x) = 0 := by
    simp_rw [gaugeMatterSymCoeff_gauge_zero]
    have h0_fn : ∀ idx : Fin (A * D),
        (fun z : EuclideanSpace ℝ (Fin D) ↦ g_coup * ∑ c : Fin A,
          C (finProdFinEquiv.symm idx).1 c a * (0 : ℝ)) = 0 := fun _ ↦ by
      ext z; simp
    have h0' : ∀ (r : ℕ) (β : Fin r → Fin D),
        iteratedPartial β (fun _ : EuclideanSpace ℝ (Fin D) ↦ (0 : ℝ)) x = 0 := fun r β ↦
      iteratedPartial_zero β x
    simp_rw [h0_fn, iteratedPartial_zero, mul_zero, h0']
    simp
  rw [hzero_gauge, zero_add, bVertJetCoeff_zero_eq]
  simp_rw [gaugeMatterSymCoeff_matter_zero]
  have hcfg : gaugeMatterConfig (A := A) (fun _ _ _ ↦ (0 : ℝ)) φ_m =
      Fin.append (fun (_ : Fin (A * D)) _ ↦ (0 : ℝ)) φ_m := by
    ext K; refine Fin.addCases (fun idx ↦ by simp [gaugeMatterConfig, Fin.append_left])
      (fun J ↦ by simp [gaugeMatterConfig, Fin.append_right]) K
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun γ _ ↦ ?_)
  have hfn : (fun y ↦ lagrangianJetPartial L_m (Fin.natAdd (A * D) I)
        ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
          have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
          change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
        (jetProlongation (gaugeMatterConfig (fun _ _ _ ↦ 0) φ_m) y) *
        iteratedPartial γ (f_m I a 0 Fin.elim0) y) =
      fun y ↦ lagrangianJetPartial (restrictMatterLagrangian L_m (constFieldJet 0)) I
        ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
          have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
          change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
        (jetProlongation φ_m y) *
        iteratedPartial γ (f_m I a 0 Fin.elim0) y := by
    ext y; congr 1; rw [hcfg]
    exact (lagrangianJetPartial_restrictMatterLagrangian hLm (0 : Fin (A * D) → ℝ) φ_m I
      ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ _ y).symm
  rw [hfn]

end Papers.arxiv_2508_10540
