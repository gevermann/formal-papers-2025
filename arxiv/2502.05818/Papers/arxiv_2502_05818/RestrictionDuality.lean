module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boqing Xue, Thang Pham, Le Q. Hung, Le Q. Ham,
   and Nguyen D. Phuong, "On a theorem of Mattila in the p-adic setting", arXiv:2502.05818
   (2025-02-09), https://arxiv.org/abs/2502.05818. Original paper copyright (c) 2025 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2502_05818/README.md.
-/

public import Papers.arxiv_2502_05818.Fourier

/-!
# Orbit Restriction-Duality and Weighted Fourier Sums (`arXiv:2502.05818`)

This module proves the Section 2 restriction-duality lemmas (`lem_Ehat_Vm`, `lem_Ehat_Vm1`) and
weighted orbit Fourier sum corollaries (`key-2-d`, `keyy-2-d`) for
B. Xue, T. Pham, L. Q. Hung, L. Q. Ham, and N. D. Phuong,
*On a theorem of Mattila in the p-adic setting* (`arXiv:2502.05818`).

## Main declarations

- `ZMod.sum_so2_mulVec_eq_card_so2Stabilizer_mul_sum_so2Orbit`:
  exact orbit-stabilizer sum identity over $\mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})$.
- `ZMod.sum_orbitSurfaceExt_dftNorm_eq`:
  exact duality identity pairing $\sum_{\mathbf{y} \in E}
  (\widehat{E}\, d\sigma_{V_{\mathbf{m}}})^\vee(\mathbf{y})$ with
  $\sum_{\mathbf{x} \in V_{\mathbf{m}}} |\widehat{E}(\mathbf{x})|^2$.
- `ZMod.sum_norm_dftNorm_so2Orbit_sq_le_of_forall_orbitDiffCount_le`:
  master fourth-moment duality estimate cancelling $|V_{\mathbf{m}}|^4$ against the extension
  fourth-moment bound.
- `ZMod.sum_norm_dftNorm_so2Orbit_sq_le_of_mod_four_eq_three`:
  duality lemma for $p \equiv 3 \pmod 4$ with explicit constant $\sqrt{3}$ (`lem_Ehat_Vm`).
- `ZMod.sum_norm_dftNorm_so2Orbit_sq_le_of_mod_four_eq_one`:
  duality lemma for $p \equiv 1 \pmod 4$ with explicit constants $\sqrt{3}$ and $\sqrt{2}$
  (`lem_Ehat_Vm1`).
- `ZMod.sum_so2Orbit_dftNorm_sq_le_of_mod_four_eq_three`:
  weighted orbit Fourier sum corollary for $p \equiv 3 \pmod 4$ (`key-2-d`).
- `ZMod.erratum_corollary_keyy2d_without_sq_counterexample`:
  compiling counterexample showing that the literal statement of Corollary `keyy-2-d` without
  squares fails as $r \to \infty$ at $p = 5$ and $A = B = \{\mathbf{0}\}$.
- `ZMod.sum_so2Orbit_dftNorm_sq_le_of_mod_four_eq_one`:
  repaired weighted orbit Fourier sum corollary for $p \equiv 1 \pmod 4$ with explicit constant
  $\sqrt{2}$ (`keyy-2-d`).

## Source correspondence

- `arXiv:2502.05818`, Section 2:
  - `\label{lem_Ehat_Vm}` (lines 427–432):
    `ZMod.sum_norm_dftNorm_so2Orbit_sq_le_of_mod_four_eq_three`.
  - `\label{lem_Ehat_Vm1}` (lines 450–460):
    `ZMod.sum_norm_dftNorm_so2Orbit_sq_le_of_mod_four_eq_one`.
  - `\label{key-2-d}` (lines 551–556):
    `ZMod.sum_so2Orbit_dftNorm_sq_le_of_mod_four_eq_three`.
  - `\label{keyy-2-d}` (lines 576–580):
    `ZMod.sum_so2Orbit_dftNorm_sq_le_of_mod_four_eq_one` and
    `ZMod.erratum_corollary_keyy2d_without_sq_counterexample`.

## Formalization Notes

Corollary `keyy-2-d` (Section 2, line 579) omits the exponent $2$ on $|\widehat{A}(\mathbf{m})|$
and $|\widehat{B}(\mathbf{m}')|$ in its displayed inequality, whereas the intended proof and its
application in Theorem `thm:9.4` use squares. Literally without squares, the bound fails for
every constant $C$ at $p = 5$ and $A = B = \{\mathbf{0}\}$ as $r \to \infty$
(`ZMod.erratum_corollary_keyy2d_without_sq_counterexample`). With the squares restored, the
bound holds unconditionally with constant $\sqrt{2}$
(`ZMod.sum_so2Orbit_dftNorm_sq_le_of_mod_four_eq_one`).
-/

@[expose] public section

open scoped BigOperators Finset Matrix

namespace ZMod

open PaperLib.ZMod

section OrbitStabilizerSum

private lemma card_so2_fiber_eq_card_so2Stabilizer {p r : ℕ} [NeZero p]
    (m : Fin 2 → ZMod (p ^ r)) {m' : Fin 2 → ZMod (p ^ r)} (hm' : m' ∈ so2Orbit p r m) :
    (Finset.univ.filter fun g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)) ↦
      g.1 *ᵥ m = m').card = #(so2Stabilizer p r m) := by
  classical
  rcases mem_so2Orbit_iff.mp hm' with ⟨g₀, rfl⟩
  refine Finset.card_bij (fun g _ ↦ g₀⁻¹ * g) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
  · intro g hg
    rw [Finset.mem_filter] at hg
    rw [mem_so2Stabilizer_iff, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hg.2,
      Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
      Matrix.one_mulVec]
  · intro h hh
    rw [mem_so2Stabilizer_iff] at hh
    refine ⟨g₀ * h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_left g₀ h⟩
    rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hh]

/-- Orbit-stabilizer sum reduction: for any $p \ne 0$,
$\mathbf{m} \in (\mathbb{Z}/p^r\mathbb{Z})^2$, and function
$F : (\mathbb{Z}/p^r\mathbb{Z})^2 \to \mathbb{R}$,
$\sum_{g \in G_r} F(g \mathbf{m}) = |\mathrm{stab}_r(\mathbf{m})|
\sum_{\mathbf{m}' \in V_{\mathbf{m}}} F(\mathbf{m}')$. -/
theorem sum_so2_mulVec_eq_card_so2Stabilizer_mul_sum_so2Orbit {p r : ℕ} [NeZero p]
    (m : Fin 2 → ZMod (p ^ r)) (F : (Fin 2 → ZMod (p ^ r)) → ℝ) :
    ∑ g : Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)), F (g.1 *ᵥ m) =
      (#(so2Stabilizer p r m) : ℝ) * ∑ m' ∈ so2Orbit p r m, F m' := by
  classical
  have hfib := Finset.sum_fiberwise_eq_sum_filter
    (Finset.univ : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r))))
    (so2Orbit p r m) (fun g ↦ g.1 *ᵥ m) (fun g ↦ F (g.1 *ᵥ m))
  have hfilt : (Finset.univ : Finset (Matrix.specialOrthogonalGroup (Fin 2) (ZMod (p ^ r)))).filter
      (fun g ↦ g.1 *ᵥ m ∈ so2Orbit p r m) = Finset.univ := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact mem_so2Orbit_iff.mpr ⟨g, rfl⟩
  rw [hfilt] at hfib
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' hm' ↦ ?_
  have hterm : ∑ g ∈ (Finset.univ : Finset (Matrix.specialOrthogonalGroup (Fin 2)
      (ZMod (p ^ r)))).filter (fun g ↦ g.1 *ᵥ m = m'), F (g.1 *ᵥ m) =
      ∑ _g ∈ (Finset.univ : Finset (Matrix.specialOrthogonalGroup (Fin 2)
        (ZMod (p ^ r)))).filter (fun g ↦ g.1 *ᵥ m = m'), F m' :=
    Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
  rw [hterm, Finset.sum_const, nsmul_eq_mul, card_so2_fiber_eq_card_so2Stabilizer m hm']

end OrbitStabilizerSum

section DualityEstimates

private lemma card_so2Orbit_pos {p r : ℕ} [NeZero p] (m : Fin 2 → ZMod (p ^ r)) :
    0 < #(so2Orbit p r m) :=
  Finset.card_pos.mpr ⟨m, mem_so2Orbit_iff.mpr ⟨1, by simp⟩⟩

/-- Duality identity between the squared Fourier mass on an orbit $V_{\mathbf{m}}$ and the
surface extension operator $(\widehat{E}\, d\sigma_{V_{\mathbf{m}}})^\vee$:
$\sum_{\mathbf{y} \in E} (\widehat{E}\, d\sigma_{V_{\mathbf{m}}})^\vee(\mathbf{y}) =
\frac{p^{2r}}{|V_{\mathbf{m}}|} \sum_{\mathbf{x} \in V_{\mathbf{m}}}
|\widehat{E}(\mathbf{x})|^2$. -/
theorem sum_orbitSurfaceExt_dftNorm_eq {p r : ℕ} [NeZero p]
    (E : Finset (Fin 2 → ZMod (p ^ r))) (m : Fin 2 → ZMod (p ^ r)) :
    ∑ y ∈ E, orbitSurfaceExt p r m (dftNorm p r (setIndicatorC E)) y =
      ((((p ^ (2 * r) : ℕ) : ℝ) / (#(so2Orbit p r m) : ℝ) *
        ∑ x ∈ so2Orbit p r m, ‖dftNorm p r (setIndicatorC E) x‖ ^ 2 : ℝ) : ℂ) := by
  have hp2r_ne : ((p ^ (2 * r) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne p))
  simp_rw [orbitSurfaceExt_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ x : Fin 2 → ZMod (p ^ r),
      ∑ y ∈ E, dftNorm p r (setIndicatorC E) x * piAddChar (p ^ r) y x =
        ((p ^ (2 * r) : ℕ) : ℂ) * ((‖dftNorm p r (setIndicatorC E) x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    rw [← Finset.mul_sum]
    have hstar : ∑ y ∈ E, piAddChar (p ^ r) y x =
        ((p ^ (2 * r) : ℕ) : ℂ) * star (dftNorm p r (setIndicatorC E) x) := by
      rw [star_dftNorm_setIndicatorC p r E x, mul_inv_cancel_left₀ hp2r_ne]
    rw [hstar]
    calc dftNorm p r (setIndicatorC E) x *
          (((p ^ (2 * r) : ℕ) : ℂ) * star (dftNorm p r (setIndicatorC E) x))
        = ((p ^ (2 * r) : ℕ) : ℂ) *
            (dftNorm p r (setIndicatorC E) x * star (dftNorm p r (setIndicatorC E) x)) := by ring
      _ = ((p ^ (2 * r) : ℕ) : ℂ) * ((‖dftNorm p r (setIndicatorC E) x‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hinner, ← Finset.mul_sum]
  push_cast
  ring

/-- Master duality bound: if the off-diagonal orbit difference count satisfies
$E_r(\mathbf{m}, \boldsymbol{\zeta}) \le M$ for all $\boldsymbol{\zeta} \neq \mathbf{0}$, then
$\sum_{\mathbf{x} \in V_{\mathbf{m}}} |\widehat{E}(\mathbf{x})|^2 \le
p^{-3r} \sqrt{1 + M}\, |E|^{3/2}$. -/
theorem sum_norm_dftNorm_so2Orbit_sq_le_of_forall_orbitDiffCount_le {p r : ℕ} [NeZero p]
    (E : Finset (Fin 2 → ZMod (p ^ r))) (m : Fin 2 → ZMod (p ^ r)) {M : ℕ}
    (hM : ∀ ζ : Fin 2 → ZMod (p ^ r), ζ ≠ 0 → orbitDiffCount p r m ζ ≤ M) :
    ∑ x ∈ so2Orbit p r m, ‖dftNorm p r (setIndicatorC E) x‖ ^ 2 ≤
      Real.sqrt (1 + (M : ℝ)) * (p : ℝ) ^ (-(3 * (r : ℝ))) * (E.card : ℝ) ^ ((3 : ℝ) / 2) := by
  let S : ℝ := ∑ x ∈ so2Orbit p r m, ‖dftNorm p r (setIndicatorC E) x‖ ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · change S ≤ _
    rw [← hS0]
    positivity
  · let g : (Fin 2 → ZMod (p ^ r)) → ℂ := orbitSurfaceExt p r m (dftNorm p r (setIndicatorC E))
    let P : ℝ := (p : ℝ) ^ (2 * r)
    have hP_cast : ((p ^ (2 * r) : ℕ) : ℝ) = P := by push_cast; rfl
    have hP_pos : 0 < P := pow_pos hp_pos _
    have hV_pos : (0 : ℝ) < #(so2Orbit p r m) := Nat.cast_pos.mpr (card_so2Orbit_pos m)
    have hduality : P / (#(so2Orbit p r m) : ℝ) * S = ‖∑ y ∈ E, g y‖ := by
      have hid := congrArg (‖·‖) (sum_orbitSurfaceExt_dftNorm_eq E m)
      have hrhs_nonneg : 0 ≤ P / (#(so2Orbit p r m) : ℝ) * S := by positivity
      rw [hP_cast, Complex.norm_real, Real.norm_of_nonneg hrhs_nonneg] at hid
      exact hid.symm
    have htri : P / (#(so2Orbit p r m) : ℝ) * S ≤ ∑ y ∈ E, ‖g y‖ :=
      hduality ▸ norm_sum_le E g
    have hcs1 : (∑ y ∈ E, ‖g y‖) ^ 2 ≤ (E.card : ℝ) * ∑ y ∈ E, ‖g y‖ ^ 2 := by
      simpa [one_pow, one_mul, Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_mul_sq_le_sq_mul_sq E (fun _ ↦ (1 : ℝ)) (fun y ↦ ‖g y‖)
    have hcs2 : (∑ y ∈ E, ‖g y‖ ^ 2) ^ 2 ≤ (E.card : ℝ) * ∑ y ∈ E, ‖g y‖ ^ 4 := by
      have h0 := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ ↦ (1 : ℝ)) (fun y ↦ ‖g y‖ ^ 2)
      have h4 : ∀ y : Fin 2 → ZMod (p ^ r), (‖g y‖ ^ 2) ^ 2 = ‖g y‖ ^ 4 := fun y ↦ by ring
      simpa [one_pow, one_mul, Finset.sum_const, nsmul_eq_mul, h4] using h0
    have hfour_E : ∑ y ∈ E, ‖g y‖ ^ 4 ≤ ∑ y : Fin 2 → ZMod (p ^ r), ‖g y‖ ^ 4 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4
    have hpow4_step1 : (P / (#(so2Orbit p r m) : ℝ) * S) ^ 4 ≤
        (E.card : ℝ) ^ 3 * ∑ y : Fin 2 → ZMod (p ^ r), ‖g y‖ ^ 4 := by
      calc (P / (#(so2Orbit p r m) : ℝ) * S) ^ 4
          ≤ (∑ y ∈ E, ‖g y‖) ^ 4 :=
            pow_le_pow_left₀ (by positivity) htri 4
        _ = ((∑ y ∈ E, ‖g y‖) ^ 2) ^ 2 := by ring
        _ ≤ ((E.card : ℝ) * ∑ y ∈ E, ‖g y‖ ^ 2) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = (E.card : ℝ) ^ 2 * (∑ y ∈ E, ‖g y‖ ^ 2) ^ 2 := by ring
        _ ≤ (E.card : ℝ) ^ 2 * ((E.card : ℝ) * ∑ y ∈ E, ‖g y‖ ^ 4) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ ≤ (E.card : ℝ) ^ 2 * ((E.card : ℝ) * ∑ y : Fin 2 → ZMod (p ^ r), ‖g y‖ ^ 4) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hfour_E (Nat.cast_nonneg _)) (sq_nonneg _)
        _ = (E.card : ℝ) ^ 3 * ∑ y : Fin 2 → ZMod (p ^ r), ‖g y‖ ^ 4 := by ring
    have hext : ∑ y : Fin 2 → ZMod (p ^ r), ‖g y‖ ^ 4 ≤
        P * (1 + (M : ℝ)) / (#(so2Orbit p r m) : ℝ) ^ 4 * S ^ 2 :=
      sum_norm_orbitSurfaceExt_pow_four_le_sum_of_forall_orbitDiffCount_le p r
        (dftNorm p r (setIndicatorC E)) hM
    have hpow4_step2 : (P / (#(so2Orbit p r m) : ℝ) * S) ^ 4 ≤
        (E.card : ℝ) ^ 3 * ((P * (1 + (M : ℝ)) / (#(so2Orbit p r m) : ℝ) ^ 4) * S ^ 2) :=
      hpow4_step1.trans (mul_le_mul_of_nonneg_left hext (pow_nonneg (Nat.cast_nonneg _) 3))
    have hfactor_pos : 0 < P ^ 4 / (#(so2Orbit p r m) : ℝ) ^ 4 * S ^ 2 := by positivity
    have hsq_bound : P ^ 4 / (#(so2Orbit p r m) : ℝ) ^ 4 * S ^ 2 * S ^ 2 ≤
        P ^ 4 / (#(so2Orbit p r m) : ℝ) ^ 4 * S ^ 2 *
          ((1 + (M : ℝ)) * P⁻¹ ^ 3 * (E.card : ℝ) ^ 3) := by
      have hlhs : P ^ 4 / (#(so2Orbit p r m) : ℝ) ^ 4 * S ^ 2 * S ^ 2 =
          (P / (#(so2Orbit p r m) : ℝ) * S) ^ 4 := by ring
      have hrhs : P ^ 4 / (#(so2Orbit p r m) : ℝ) ^ 4 * S ^ 2 *
          ((1 + (M : ℝ)) * P⁻¹ ^ 3 * (E.card : ℝ) ^ 3) =
          (E.card : ℝ) ^ 3 * ((P * (1 + (M : ℝ)) / (#(so2Orbit p r m) : ℝ) ^ 4) * S ^ 2) := by
        field_simp [hP_pos.ne', hV_pos.ne']
      rw [hlhs, hrhs]
      exact hpow4_step2
    have hS_sq_le : S ^ 2 ≤ (1 + (M : ℝ)) * P⁻¹ ^ 3 * (E.card : ℝ) ^ 3 :=
      le_of_mul_le_mul_left hsq_bound hfactor_pos
    have hP_pow : P⁻¹ ^ 3 = ((p : ℝ) ^ (-(3 * (r : ℝ)))) ^ 2 := by
      have hP_eq : P = (p : ℝ) ^ (2 * (r : ℝ)) := by
        dsimp only [P]
        rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
      rw [hP_eq, ← Real.rpow_neg hp_pos.le, ← Real.rpow_mul_natCast hp_pos.le,
        ← Real.rpow_mul_natCast hp_pos.le]
      congr 1
      push_cast
      ring
    have hE_pow : ((E.card : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (E.card : ℝ) ^ 3 := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), show ((3 : ℝ) / 2) * (2 : ℕ) = 3 by norm_num,
        Real.rpow_ofNat]
    have hrhs_sq : (Real.sqrt (1 + (M : ℝ)) * (p : ℝ) ^ (-(3 * (r : ℝ))) *
        (E.card : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 =
        (1 + (M : ℝ)) * P⁻¹ ^ 3 * (E.card : ℝ) ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← hP_pow, hE_pow]
    exact le_of_sq_le_sq (hrhs_sq.symm ▸ hS_sq_le) (by positivity)

private lemma rpow_le_of_add_one_mul_le {p : ℕ} [Fact p.Prime] {M : ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    {a : ℝ} (hM : 1 + (M : ℝ) ≤ c * (p : ℝ) ^ a) :
    Real.sqrt (1 + (M : ℝ)) ≤ Real.sqrt c * (p : ℝ) ^ (a / 2) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsq : Real.sqrt (1 + (M : ℝ)) ^ 2 ≤ (Real.sqrt c * (p : ℝ) ^ (a / 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hc0,
      ← Real.rpow_mul_natCast hp_pos.le, show a / 2 * (2 : ℕ) = a by norm_num]
    exact hM
  exact le_of_sq_le_sq hsq (by positivity)

private lemma real_pow_sub_one_le_add_mul {p r v : ℕ} (hp : p.Prime) (hv : v < r) :
    1 + ((2 * p ^ (r - v - 1) : ℕ) : ℝ) ≤ (3 : ℝ) * (p : ℝ) ^ ((r : ℝ) - (v : ℝ) - 1) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h1_le : (1 : ℝ) ≤ (p : ℝ) ^ (r - v - 1) := one_le_pow₀ (by exact_mod_cast hp.one_le)
  have hpow_eq : (p : ℝ) ^ (r - v - 1) = (p : ℝ) ^ ((r : ℝ) - (v : ℝ) - 1) := by
    rw [Real.rpow_sub hp_pos, Real.rpow_sub hp_pos, Real.rpow_natCast, Real.rpow_natCast,
      Real.rpow_one]
    have hnat : (p : ℝ) ^ r = (p : ℝ) ^ (r - v - 1) * (p : ℝ) ^ v * (p : ℝ) := by
      have hexp : r = (r - v - 1) + v + 1 := by omega
      nth_rw 1 [hexp, pow_add, pow_add, pow_one]
    rw [hnat]
    field_simp [hp_pos.ne']
  rw [← hpow_eq]
  push_cast
  linarith

/-- **Restriction-duality lemma for $p \equiv 3 \pmod 4$** (Section 2 Lemma `lem_Ehat_Vm`,
lines 427–432): for any prime $p \equiv 3 \pmod 4$, $r \ge 1$, $E \subseteq
(\mathbb{Z}/p^r\mathbb{Z})^2$, and $\mathbf{m} \ne \mathbf{0}$,
$\sum_{\mathbf{x} \in V_{\mathbf{m}}} |\widehat{E}(\mathbf{x})|^2 \le
\sqrt{3}\, p^{-(5r + v_{\mathbf{m}} + 1)/2} |E|^{3/2}$. -/
theorem sum_norm_dftNorm_so2Orbit_sq_le_of_mod_four_eq_three {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hr : 1 ≤ r) (E : Finset (Fin 2 → ZMod (p ^ r)))
    {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0) :
    ∑ x ∈ so2Orbit p r m, ‖dftNorm p r (setIndicatorC E) x‖ ^ 2 ≤
      Real.sqrt 3 * (p : ℝ) ^ (-((5 * (r : ℝ) + (vecPadicVal p r m : ℝ) + 1) / 2)) *
        (E.card : ℝ) ^ ((3 : ℝ) / 2) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hv_lt : vecPadicVal p r m < r := vecPadicVal_lt_of_ne_zero hm
  have hsqrt := rpow_le_of_add_one_mul_le (by norm_num) (real_pow_sub_one_le_add_mul hp hv_lt)
  have hbase := sum_norm_dftNorm_so2Orbit_sq_le_of_forall_orbitDiffCount_le E m
    (M := 2 * p ^ (r - vecPadicVal p r m - 1))
    (fun ζ hζ ↦ orbitDiffCount_le_two_mul_of_mod_four_eq_three hp4 hr hm hζ)
  refine hbase.trans ?_
  calc Real.sqrt (1 + ((2 * p ^ (r - vecPadicVal p r m - 1) : ℕ) : ℝ)) *
        (p : ℝ) ^ (-(3 * (r : ℝ))) * (E.card : ℝ) ^ ((3 : ℝ) / 2)
      ≤ Real.sqrt 3 * (p : ℝ) ^ (((r : ℝ) - (vecPadicVal p r m : ℝ) - 1) / 2) *
          (p : ℝ) ^ (-(3 * (r : ℝ))) * (E.card : ℝ) ^ ((3 : ℝ) / 2) := by
        gcongr
    _ = Real.sqrt 3 * (p : ℝ) ^ (-((5 * (r : ℝ) + (vecPadicVal p r m : ℝ) + 1) / 2)) *
          (E.card : ℝ) ^ ((3 : ℝ) / 2) := by
        have hadd : (p : ℝ) ^ (((r : ℝ) - (vecPadicVal p r m : ℝ) - 1) / 2) *
            (p : ℝ) ^ (-(3 * (r : ℝ))) =
            (p : ℝ) ^ (-((5 * (r : ℝ) + (vecPadicVal p r m : ℝ) + 1) / 2)) := by
          rw [← Real.rpow_add hp_pos]
          congr 1
          ring
        rw [mul_assoc (Real.sqrt 3), hadd]

/-- **Restriction-duality lemma for $p \equiv 1 \pmod 4$** (Section 2 Lemma `lem_Ehat_Vm1`,
lines 450–460): for any prime $p \equiv 1 \pmod 4$, $r \ge 1$, $E \subseteq
(\mathbb{Z}/p^r\mathbb{Z})^2$, and $\mathbf{m} \ne \mathbf{0}$,
- when $\|\tilde{\mathbf{m}}\| \not\equiv 0 \pmod p$,
  $\sum_{\mathbf{x} \in V_{\mathbf{m}}} |\widehat{E}(\mathbf{x})|^2 \le
  \sqrt{3}\, p^{-(5r + v_{\mathbf{m}} + 1)/2} |E|^{3/2}$;
- unconditionally (and in particular when $\|\tilde{\mathbf{m}}\| \equiv 0 \pmod p$),
  $\sum_{\mathbf{x} \in V_{\mathbf{m}}} |\widehat{E}(\mathbf{x})|^2 \le
  \sqrt{2}\, p^{-(5r + v_{\mathbf{m}})/2} |E|^{3/2}$. -/
theorem sum_norm_dftNorm_so2Orbit_sq_le_of_mod_four_eq_one {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) (hr : 1 ≤ r) (E : Finset (Fin 2 → ZMod (p ^ r)))
    {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0) :
    (ZMod.castHom (dvd_pow_self p (Nat.sub_ne_zero_of_lt (vecPadicVal_lt_of_ne_zero hm)))
        (ZMod p) (sqNorm (primPart p r m)) ≠ 0 →
      ∑ x ∈ so2Orbit p r m, ‖dftNorm p r (setIndicatorC E) x‖ ^ 2 ≤
        Real.sqrt 3 * (p : ℝ) ^ (-((5 * (r : ℝ) + (vecPadicVal p r m : ℝ) + 1) / 2)) *
          (E.card : ℝ) ^ ((3 : ℝ) / 2)) ∧
    ∑ x ∈ so2Orbit p r m, ‖dftNorm p r (setIndicatorC E) x‖ ^ 2 ≤
      Real.sqrt 2 * (p : ℝ) ^ (-((5 * (r : ℝ) + (vecPadicVal p r m : ℝ)) / 2)) *
        (E.card : ℝ) ^ ((3 : ℝ) / 2) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hv_lt : vecPadicVal p r m < r := vecPadicVal_lt_of_ne_zero hm
  constructor
  · intro hsq
    have hunit : IsUnit (sqNorm (primPart p r m)) :=
      (isUnit_sqNorm_primPart_iff_castHom_ne_zero hm).mpr hsq
    have hsqrt := rpow_le_of_add_one_mul_le (by norm_num) (real_pow_sub_one_le_add_mul hp hv_lt)
    have hbase := sum_norm_dftNorm_so2Orbit_sq_le_of_forall_orbitDiffCount_le E m
      (M := 2 * p ^ (r - vecPadicVal p r m - 1))
      (fun ζ hζ ↦ orbitDiffCount_le_two_mul_of_isUnit_sqNorm (by omega) hr hm hζ hunit)
    refine hbase.trans ?_
    calc Real.sqrt (1 + ((2 * p ^ (r - vecPadicVal p r m - 1) : ℕ) : ℝ)) *
          (p : ℝ) ^ (-(3 * (r : ℝ))) * (E.card : ℝ) ^ ((3 : ℝ) / 2)
        ≤ Real.sqrt 3 * (p : ℝ) ^ (((r : ℝ) - (vecPadicVal p r m : ℝ) - 1) / 2) *
            (p : ℝ) ^ (-(3 * (r : ℝ))) * (E.card : ℝ) ^ ((3 : ℝ) / 2) := by
          gcongr
      _ = Real.sqrt 3 * (p : ℝ) ^ (-((5 * (r : ℝ) + (vecPadicVal p r m : ℝ) + 1) / 2)) *
            (E.card : ℝ) ^ ((3 : ℝ) / 2) := by
          have hadd : (p : ℝ) ^ (((r : ℝ) - (vecPadicVal p r m : ℝ) - 1) / 2) *
              (p : ℝ) ^ (-(3 * (r : ℝ))) =
              (p : ℝ) ^ (-((5 * (r : ℝ) + (vecPadicVal p r m : ℝ) + 1) / 2)) := by
            rw [← Real.rpow_add hp_pos]
            congr 1
            ring
          rw [mul_assoc (Real.sqrt 3), hadd]
  · have h1_le : (1 : ℝ) ≤ (p : ℝ) ^ (r - vecPadicVal p r m) :=
      one_le_pow₀ (by exact_mod_cast hp.one_le)
    have hM_bound : 1 + ((p ^ (r - vecPadicVal p r m) : ℕ) : ℝ) ≤
        (2 : ℝ) * (p : ℝ) ^ ((r : ℝ) - (vecPadicVal p r m : ℝ)) := by
      have hpow_eq : (p : ℝ) ^ (r - vecPadicVal p r m) =
          (p : ℝ) ^ ((r : ℝ) - (vecPadicVal p r m : ℝ)) := by
        rw [Real.rpow_sub hp_pos, Real.rpow_natCast, Real.rpow_natCast]
        have hnat : (p : ℝ) ^ r =
            (p : ℝ) ^ (r - vecPadicVal p r m) * (p : ℝ) ^ vecPadicVal p r m := by
          have hexp : r = (r - vecPadicVal p r m) + vecPadicVal p r m := by omega
          nth_rw 1 [hexp, pow_add]
        rw [hnat]
        field_simp [hp_pos.ne']
      rw [← hpow_eq]
      push_cast
      linarith
    have hsqrt := rpow_le_of_add_one_mul_le (by norm_num) hM_bound
    have hbase := sum_norm_dftNorm_so2Orbit_sq_le_of_forall_orbitDiffCount_le E m
      (M := p ^ (r - vecPadicVal p r m))
      (fun ζ hζ ↦ orbitDiffCount_le (by omega) hr hm hζ)
    refine hbase.trans ?_
    calc Real.sqrt (1 + ((p ^ (r - vecPadicVal p r m) : ℕ) : ℝ)) *
          (p : ℝ) ^ (-(3 * (r : ℝ))) * (E.card : ℝ) ^ ((3 : ℝ) / 2)
        ≤ Real.sqrt 2 * (p : ℝ) ^ (((r : ℝ) - (vecPadicVal p r m : ℝ)) / 2) *
            (p : ℝ) ^ (-(3 * (r : ℝ))) * (E.card : ℝ) ^ ((3 : ℝ) / 2) := by
          gcongr
      _ = Real.sqrt 2 * (p : ℝ) ^ (-((5 * (r : ℝ) + (vecPadicVal p r m : ℝ)) / 2)) *
            (E.card : ℝ) ^ ((3 : ℝ) / 2) := by
          have hadd : (p : ℝ) ^ (((r : ℝ) - (vecPadicVal p r m : ℝ)) / 2) *
              (p : ℝ) ^ (-(3 * (r : ℝ))) =
              (p : ℝ) ^ (-((5 * (r : ℝ) + (vecPadicVal p r m : ℝ)) / 2)) := by
            rw [← Real.rpow_add hp_pos]
            congr 1
            ring
          rw [mul_assoc (Real.sqrt 2), hadd]

end DualityEstimates

section WeightedFourierSums

private lemma sum_erase_zero_norm_dftNorm_sq_le {p r : ℕ} [NeZero p]
    (A : Finset (Fin 2 → ZMod (p ^ r))) :
    ∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
      ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 ≤
      (p : ℝ) ^ (-(2 * (r : ℝ))) * (A.card : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hsub := Finset.sum_le_univ_sum_of_nonneg
    (s := Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)))
    (f := fun m ↦ ‖dftNorm p r (setIndicatorC A) m‖ ^ 2) (fun _ ↦ sq_nonneg _)
  rw [plancherel_dftNorm_setIndicatorC] at hsub
  have hpow : ((p ^ (2 * r) : ℕ) : ℝ)⁻¹ = (p : ℝ) ^ (-(2 * (r : ℝ))) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_neg hp_pos.le, Nat.cast_mul,
      Nat.cast_ofNat]
  rwa [hpow] at hsub

/-- **Weighted orbit Fourier sum for $p \equiv 3 \pmod 4$** (Section 2 Corollary `key-2-d`,
lines 551–556):
$\sum_{\mathbf{m} \ne \mathbf{0}} \sum_{\mathbf{m}' \in V_{\mathbf{m}}}
p^{v_{\mathbf{m}}} |\widehat{A}(\mathbf{m})|^2 |\widehat{B}(\mathbf{m}')|^2 \le
\sqrt{3}\, p^{-4r - 1} |A| |B|^{3/2}$. -/
theorem sum_so2Orbit_dftNorm_sq_le_of_mod_four_eq_three {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hr : 1 ≤ r) (A B : Finset (Fin 2 → ZMod (p ^ r))) :
    ∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
      ∑ m' ∈ so2Orbit p r m,
        (p : ℝ) ^ vecPadicVal p r m *
          ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
          ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2 ≤
      Real.sqrt 3 * (p : ℝ) ^ (-(4 * (r : ℝ) + 1)) *
        (A.card : ℝ) * (B.card : ℝ) ^ ((3 : ℝ) / 2) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hterm : ∀ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
      (∑ m' ∈ so2Orbit p r m,
        (p : ℝ) ^ vecPadicVal p r m *
          ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
          ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2) ≤
      ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
        (Real.sqrt 3 * (p : ℝ) ^ (-(2 * (r : ℝ) + 1)) * (B.card : ℝ) ^ ((3 : ℝ) / 2)) := by
    intro m hm
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hv_lt : vecPadicVal p r m < r := vecPadicVal_lt_of_ne_zero hm0
    have hfactor : (∑ m' ∈ so2Orbit p r m,
        (p : ℝ) ^ vecPadicVal p r m *
          ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
          ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2) =
        ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
          ((p : ℝ) ^ vecPadicVal p r m *
            ∑ m' ∈ so2Orbit p r m, ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      ring
    rw [hfactor]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hlem := sum_norm_dftNorm_so2Orbit_sq_le_of_mod_four_eq_three hp4 hr B hm0
    calc (p : ℝ) ^ vecPadicVal p r m *
          ∑ m' ∈ so2Orbit p r m, ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2
        ≤ (p : ℝ) ^ vecPadicVal p r m *
            (Real.sqrt 3 * (p : ℝ) ^ (-((5 * (r : ℝ) + (vecPadicVal p r m : ℝ) + 1) / 2)) *
              (B.card : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hlem (pow_nonneg hp_pos.le _)
      _ = Real.sqrt 3 * (p : ℝ) ^ (((vecPadicVal p r m : ℝ) -
            (5 * (r : ℝ) + (vecPadicVal p r m : ℝ) + 1) / 2)) *
            (B.card : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_natCast (p : ℝ) (vecPadicVal p r m)]
          have hadd := Real.rpow_add hp_pos (vecPadicVal p r m : ℝ)
            (-((5 * (r : ℝ) + (vecPadicVal p r m : ℝ) + 1) / 2))
          rw [sub_eq_add_neg, hadd]
          ring
      _ ≤ Real.sqrt 3 * (p : ℝ) ^ (-(2 * (r : ℝ) + 1)) * (B.card : ℝ) ^ ((3 : ℝ) / 2) := by
          have hv_nat : vecPadicVal p r m ≤ r - 1 := by omega
          have hv_real : (vecPadicVal p r m : ℝ) ≤ (r : ℝ) - 1 := by
            rw [← Nat.cast_one, ← Nat.cast_sub hr]
            exact_mod_cast hv_nat
          have hexp : (vecPadicVal p r m : ℝ) -
              (5 * (r : ℝ) + (vecPadicVal p r m : ℝ) + 1) / 2 ≤ -(2 * (r : ℝ) + 1) := by
            linarith
          have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
          have hrpow_le := Real.rpow_le_rpow_of_exponent_le hp_ge1 hexp
          gcongr
  calc ∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
        ∑ m' ∈ so2Orbit p r m,
          (p : ℝ) ^ vecPadicVal p r m *
            ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
            ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2
      ≤ ∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
          ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
            (Real.sqrt 3 * (p : ℝ) ^ (-(2 * (r : ℝ) + 1)) * (B.card : ℝ) ^ ((3 : ℝ) / 2)) :=
        Finset.sum_le_sum hterm
    _ = (∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
          ‖dftNorm p r (setIndicatorC A) m‖ ^ 2) *
          (Real.sqrt 3 * (p : ℝ) ^ (-(2 * (r : ℝ) + 1)) * (B.card : ℝ) ^ ((3 : ℝ) / 2)) := by
        rw [Finset.sum_mul]
    _ ≤ ((p : ℝ) ^ (-(2 * (r : ℝ))) * (A.card : ℝ)) *
          (Real.sqrt 3 * (p : ℝ) ^ (-(2 * (r : ℝ) + 1)) * (B.card : ℝ) ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right (sum_erase_zero_norm_dftNorm_sq_le A) (by positivity)
    _ = Real.sqrt 3 * (p : ℝ) ^ (-(4 * (r : ℝ) + 1)) *
          (A.card : ℝ) * (B.card : ℝ) ^ ((3 : ℝ) / 2) := by
        have hadd := Real.rpow_add hp_pos (-(2 * (r : ℝ))) (-(2 * (r : ℝ) + 1))
        rw [show -(2 * (r : ℝ)) + -(2 * (r : ℝ) + 1) = -(4 * (r : ℝ) + 1) by ring] at hadd
        rw [hadd]
        ring

/-- **Erratum counterexample for Corollary `keyy-2-d` (omitted `^ 2` exponents)**:
for every constant $C \in \mathbb{R}$, taking $p = 5 \equiv 1 \pmod 4$, sufficiently large
$r \ge 1$, and $A = B = \{\mathbf{0}\}$ gives nonempty sets whose unsquared weighted orbit Fourier
sum satisfies
$C \cdot p^{-4r - 1/2} |A| |B|^{3/2} <
\sum_{\mathbf{m} \ne \mathbf{0}} \sum_{\mathbf{m}' \in V_{\mathbf{m}}}
p^{v_{\mathbf{m}}} |\widehat{A}(\mathbf{m})| |\widehat{B}(\mathbf{m}')|$. -/
theorem erratum_corollary_keyy2d_without_sq_counterexample :
    ∀ C : ℝ, ∃ (p r : ℕ) (_ : Fact p.Prime),
      p % 4 = 1 ∧ 1 ≤ r ∧ ∃ A B : Finset (Fin 2 → ZMod (p ^ r)),
        A.Nonempty ∧ B.Nonempty ∧
        C * (p : ℝ) ^ (-(4 * (r : ℝ) + 1 / 2)) *
            (A.card : ℝ) * (B.card : ℝ) ^ ((3 : ℝ) / 2) <
          ∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
            ∑ m' ∈ so2Orbit p r m,
              (p : ℝ) ^ vecPadicVal p r m *
                ‖dftNorm p r (setIndicatorC A) m‖ *
                ‖dftNorm p r (setIndicatorC B) m'‖ := by
  intro C
  obtain ⟨N, hN⟩ := exists_nat_gt C
  let r : ℕ := N + 1
  have hr : 1 ≤ r := Nat.succ_pos N
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let A : Finset (Fin 2 → ZMod (5 ^ r)) := {0}
  refine ⟨5, r, hp5, by decide, hr, A, A, ⟨0, Finset.mem_singleton_self 0⟩,
    ⟨0, Finset.mem_singleton_self 0⟩, ?_⟩
  have hdft : ∀ u : Fin 2 → ZMod (5 ^ r),
      ‖dftNorm 5 r (setIndicatorC A) u‖ = ((5 ^ (2 * r) : ℕ) : ℝ)⁻¹ := fun u ↦ by
    have heval : dftNorm 5 r (setIndicatorC A) u = ((5 ^ (2 * r) : ℕ) : ℂ)⁻¹ := by
      rw [dftNorm_apply]
      have hsum : ∑ x : Fin 2 → ZMod (5 ^ r),
          star (piAddChar (5 ^ r) u x) * setIndicatorC A x = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [A, setIndicatorC_apply]
        · intro x _ hx0
          simp [A, setIndicatorC_apply, hx0]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ 0))
      rw [hsum, mul_one]
    rw [heval, norm_inv, Complex.norm_natCast]
  have hterm : ∀ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (5 ^ r)),
      (∑ m' ∈ so2Orbit 5 r m,
        ((5 : ℕ) : ℝ) ^ vecPadicVal 5 r m *
          ‖dftNorm 5 r (setIndicatorC A) m‖ *
          ‖dftNorm 5 r (setIndicatorC A) m'‖) =
      ((5 ^ (r - 1) * 4 : ℕ) : ℝ) * ((5 ^ (2 * r) : ℕ) : ℝ)⁻¹ ^ 2 := by
    intro m hm
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hv_lt : vecPadicVal 5 r m < r := vecPadicVal_lt_of_ne_zero hm0
    have hsum_m : (∑ m' ∈ so2Orbit 5 r m,
        ((5 : ℕ) : ℝ) ^ vecPadicVal 5 r m *
          ‖dftNorm 5 r (setIndicatorC A) m‖ *
          ‖dftNorm 5 r (setIndicatorC A) m'‖) =
        ((5 ^ vecPadicVal 5 r m * #(so2Orbit 5 r m) : ℕ) : ℝ) *
          ((5 ^ (2 * r) : ℕ) : ℝ)⁻¹ ^ 2 := by
      simp_rw [hdft]
      rw [Finset.sum_const, nsmul_eq_mul]
      push_cast
      ring
    have horb : 5 ^ vecPadicVal 5 r m * #(so2Orbit 5 r m) = 5 ^ (r - 1) * 4 := by
      rw [card_so2Orbit_of_mod_four_eq_one (by decide) hr hm0, show 5 - 1 = 4 by decide,
        ← mul_assoc, ← pow_add, show vecPadicVal 5 r m + (r - vecPadicVal 5 r m - 1) =
          r - 1 by omega]
    rw [hsum_m, horb]
  have hcard_erase : (Finset.univ.erase (0 : Fin 2 → ZMod (5 ^ r))).card = 5 ^ (2 * r) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm]
  have hlhs : (∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (5 ^ r)),
      ∑ m' ∈ so2Orbit 5 r m,
        ((5 : ℕ) : ℝ) ^ vecPadicVal 5 r m *
          ‖dftNorm 5 r (setIndicatorC A) m‖ *
          ‖dftNorm 5 r (setIndicatorC A) m'‖) =
      (((5 ^ (2 * r) - 1) * (5 ^ (r - 1) * 4) : ℕ) : ℝ) * (5 : ℝ) ^ (-(4 * (r : ℝ))) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard_erase]
    have hpow : ((5 ^ (2 * r) : ℕ) : ℝ)⁻¹ ^ 2 = (5 : ℝ) ^ (-(4 * (r : ℝ))) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (5 : ℝ) (2 * r),
        ← Real.rpow_neg (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
      congr 1
      push_cast
      ring
    rw [hpow]
    push_cast
    ring
  have hrhs_A : (A.card : ℝ) = 1 := by simp [A]
  have h5_half : (5 : ℝ) ^ (-(4 * (r : ℝ) + 1 / 2)) ≤ (5 : ℝ) ^ (-(4 * (r : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h5_pos : 0 < (5 : ℝ) ^ (-(4 * (r : ℝ) + 1 / 2)) := by positivity
  simp only [Nat.cast_ofNat] at hlhs ⊢
  rw [hlhs, hrhs_A, mul_one, Real.one_rpow, mul_one]
  by_cases hC0 : C ≤ 0
  · have hle0 : C * (5 : ℝ) ^ (-(4 * (r : ℝ) + 1 / 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC0 h5_pos.le
    have hpos_lhs : 0 < (((5 ^ (2 * r) - 1) * (5 ^ (r - 1) * 4) : ℕ) : ℝ) *
        (5 : ℝ) ^ (-(4 * (r : ℝ))) := by
      have h2r_gt : 1 < 5 ^ (2 * r) := one_lt_pow₀ (by decide) (by omega)
      have hnat : 0 < (5 ^ (2 * r) - 1) * (5 ^ (r - 1) * 4) :=
        mul_pos (Nat.sub_pos_of_lt h2r_gt) (by positivity)
      exact mul_pos (Nat.cast_pos.mpr hnat) (by positivity)
    exact hle0.trans_lt hpos_lhs
  · push Not at hC0
    have hN_lt : N < (5 ^ (2 * r) - 1) * (5 ^ (r - 1) * 4) := by
      have h2r : 25 ≤ 5 ^ (2 * r) := by
        calc (25 : ℕ) = 5 ^ (2 * 1) := by norm_num
          _ ≤ 5 ^ (2 * r) := Nat.pow_le_pow_right (by decide) (by omega)
      have h24 : 24 ≤ 5 ^ (2 * r) - 1 := by omega
      have hpowN : N < 5 ^ N := Nat.lt_pow_self (by decide : 1 < 5)
      have hr1 : r - 1 = N := by omega
      rw [hr1]
      calc N < 5 ^ N := hpowN
        _ ≤ 24 * (5 ^ N * 4) := by omega
        _ ≤ (5 ^ (2 * r) - 1) * (5 ^ N * 4) := Nat.mul_le_mul_right _ h24
    have hC_lt : C < (((5 ^ (2 * r) - 1) * (5 ^ (r - 1) * 4) : ℕ) : ℝ) :=
      hN.trans (Nat.cast_lt.mpr hN_lt)
    calc C * (5 : ℝ) ^ (-(4 * (r : ℝ) + 1 / 2))
        ≤ C * (5 : ℝ) ^ (-(4 * (r : ℝ))) := mul_le_mul_of_nonneg_left h5_half hC0.le
      _ < (((5 ^ (2 * r) - 1) * (5 ^ (r - 1) * 4) : ℕ) : ℝ) * (5 : ℝ) ^ (-(4 * (r : ℝ))) :=
          mul_lt_mul_of_pos_right hC_lt (by positivity)

/-- **Repaired weighted orbit Fourier sum for $p \equiv 1 \pmod 4$** (Section 2 Corollary
`keyy-2-d`, lines 576–580, with the required `^ 2` exponents):
$\sum_{\mathbf{m} \ne \mathbf{0}} \sum_{\mathbf{m}' \in V_{\mathbf{m}}}
p^{v_{\mathbf{m}}} |\widehat{A}(\mathbf{m})|^2 |\widehat{B}(\mathbf{m}')|^2 \le
\sqrt{2}\, p^{-4r - 1/2} |A| |B|^{3/2}$. -/
theorem sum_so2Orbit_dftNorm_sq_le_of_mod_four_eq_one {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) (hr : 1 ≤ r) (A B : Finset (Fin 2 → ZMod (p ^ r))) :
    ∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
      ∑ m' ∈ so2Orbit p r m,
        (p : ℝ) ^ vecPadicVal p r m *
          ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
          ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2 ≤
      Real.sqrt 2 * (p : ℝ) ^ (-(4 * (r : ℝ) + 1 / 2)) *
        (A.card : ℝ) * (B.card : ℝ) ^ ((3 : ℝ) / 2) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hterm : ∀ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
      (∑ m' ∈ so2Orbit p r m,
        (p : ℝ) ^ vecPadicVal p r m *
          ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
          ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2) ≤
      ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
        (Real.sqrt 2 * (p : ℝ) ^ (-(2 * (r : ℝ) + 1 / 2)) * (B.card : ℝ) ^ ((3 : ℝ) / 2)) := by
    intro m hm
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hv_lt : vecPadicVal p r m < r := vecPadicVal_lt_of_ne_zero hm0
    have hfactor : (∑ m' ∈ so2Orbit p r m,
        (p : ℝ) ^ vecPadicVal p r m *
          ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
          ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2) =
        ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
          ((p : ℝ) ^ vecPadicVal p r m *
            ∑ m' ∈ so2Orbit p r m, ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      ring
    rw [hfactor]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hlem := (sum_norm_dftNorm_so2Orbit_sq_le_of_mod_four_eq_one hp4 hr B hm0).2
    calc (p : ℝ) ^ vecPadicVal p r m *
          ∑ m' ∈ so2Orbit p r m, ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2
        ≤ (p : ℝ) ^ vecPadicVal p r m *
            (Real.sqrt 2 * (p : ℝ) ^ (-((5 * (r : ℝ) + (vecPadicVal p r m : ℝ)) / 2)) *
              (B.card : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hlem (pow_nonneg hp_pos.le _)
      _ = Real.sqrt 2 * (p : ℝ) ^ (((vecPadicVal p r m : ℝ) -
            (5 * (r : ℝ) + (vecPadicVal p r m : ℝ)) / 2)) *
            (B.card : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_natCast (p : ℝ) (vecPadicVal p r m)]
          have hadd := Real.rpow_add hp_pos (vecPadicVal p r m : ℝ)
            (-((5 * (r : ℝ) + (vecPadicVal p r m : ℝ)) / 2))
          rw [sub_eq_add_neg, hadd]
          ring
      _ ≤ Real.sqrt 2 * (p : ℝ) ^ (-(2 * (r : ℝ) + 1 / 2)) * (B.card : ℝ) ^ ((3 : ℝ) / 2) := by
          have hv_nat : vecPadicVal p r m ≤ r - 1 := by omega
          have hv_real : (vecPadicVal p r m : ℝ) ≤ (r : ℝ) - 1 := by
            rw [← Nat.cast_one, ← Nat.cast_sub hr]
            exact_mod_cast hv_nat
          have hexp : (vecPadicVal p r m : ℝ) -
              (5 * (r : ℝ) + (vecPadicVal p r m : ℝ)) / 2 ≤ -(2 * (r : ℝ) + 1 / 2) := by
            linarith
          have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
          have hrpow_le := Real.rpow_le_rpow_of_exponent_le hp_ge1 hexp
          gcongr
  calc ∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
        ∑ m' ∈ so2Orbit p r m,
          (p : ℝ) ^ vecPadicVal p r m *
            ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
            ‖dftNorm p r (setIndicatorC B) m'‖ ^ 2
      ≤ ∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
          ‖dftNorm p r (setIndicatorC A) m‖ ^ 2 *
            (Real.sqrt 2 * (p : ℝ) ^ (-(2 * (r : ℝ) + 1 / 2)) * (B.card : ℝ) ^ ((3 : ℝ) / 2)) :=
        Finset.sum_le_sum hterm
    _ = (∑ m ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
          ‖dftNorm p r (setIndicatorC A) m‖ ^ 2) *
          (Real.sqrt 2 * (p : ℝ) ^ (-(2 * (r : ℝ) + 1 / 2)) * (B.card : ℝ) ^ ((3 : ℝ) / 2)) := by
        rw [Finset.sum_mul]
    _ ≤ ((p : ℝ) ^ (-(2 * (r : ℝ))) * (A.card : ℝ)) *
          (Real.sqrt 2 * (p : ℝ) ^ (-(2 * (r : ℝ) + 1 / 2)) * (B.card : ℝ) ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right (sum_erase_zero_norm_dftNorm_sq_le A) (by positivity)
    _ = Real.sqrt 2 * (p : ℝ) ^ (-(4 * (r : ℝ) + 1 / 2)) *
          (A.card : ℝ) * (B.card : ℝ) ^ ((3 : ℝ) / 2) := by
        have hadd := Real.rpow_add hp_pos (-(2 * (r : ℝ))) (-(2 * (r : ℝ) + 1 / 2))
        rw [show -(2 * (r : ℝ)) + -(2 * (r : ℝ) + 1 / 2) = -(4 * (r : ℝ) + 1 / 2) by ring] at hadd
        rw [hadd]
        ring

end WeightedFourierSums

end ZMod
