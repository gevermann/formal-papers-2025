module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Burnham-Schmidt, Nicolle González,
   "Pinnacles for complex reflection groups", arXiv:2510.03580,
   https://arxiv.org/abs/2510.03580, DOI: https://doi.org/10.1016/j.disc.2026.115222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03580.Witness

/-!
# Admissible Pinnacle Sets for Complex Reflection Groups and Divisibility Inclusions

Admissible pinnacle finsets `apsComplexFinset` ($\APS_d(m, p, n)$) and `apsComplexAllFinset`
($\APS(m, p, n)$) for $G(m, p, n)$, normality of `imprimitiveWreathSubgroup`, anti-monotonicity
under $q \mid p \mid m$, the canonical-witness upper bound $\varepsilon_w \le
\varepsilon_{\omega_P}$, and V-shaped non-peak interval invariance, under standard Lean axioms.

## Main declarations

- `apsComplexFinset`, `apsComplexAllFinset`, `apsComplexFinset_floor_eq_apsComplexAllFinset`,
  `instNormalImprimitiveWreathSubgroup`, `mem_apsComplexFinset_iff_exists_imprimitiveGroupG`.
- `imprimitiveGroupG_anti_dvd`, `imprimitiveWreathSubgroup_anti_dvd`,
  `apsComplexFinset_anti_dvd`, `apsComplexAllFinset_anti_dvd`,
  `source_erratum_nestedgroups_counterexample`, `source_erratum_APSinclusion_counterexample`.
- `isPeakAt_of_coordOf_mem_wNormSet`, `sum_peak_expOf_eq`,
  `epsilonSum_le_epsilonSum_canonicalWitness`, `pin_eq_of_vShape_on_interval`.

## Source correspondence

Corresponds to Section 3 of `Arxiv.tex` (`arXiv:2510.03580`,
lines 912–947; `\label{def:APS-ComplexRflGrp}`, `\label{eq:nestedgroups}`,
`\label{eq:APSinclusion}`, upper bound of `\label{lem:epsilon-range}`).
In `\label{eq:nestedgroups}` and `\label{eq:APSinclusion}` (`Arxiv.tex` lines 921–924, 934–937),
$q \mid p \mid m$ reverses the printed inclusions to $G(m, p, n) \le G(m, q, n)$ and
$\APS_d(m, p, n) \subseteq \APS_d(m, q, n)$ (`source_erratum_nestedgroups_counterexample`,
`source_erratum_APSinclusion_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

open ComplexReflectionGroup

section ComplexAPSAndInclusions

/-- The finset $\APS_d(m, p, n)$ of admissible pinnacle sets of `EquivariantWreathPerm m n` of
cardinality at most `d` realized by witnesses `w` with `p ∣ epsilonSum hm w`. -/
noncomputable def apsComplexFinset (m p n d : ℕ) : Finset (Finset (WreathElem m n)) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun P : Finset (WreathElem m n) ↦
    ∃ hm : 0 < m, P.card ≤ d ∧ ∃ w : EquivariantWreathPerm m n,
      p ∣ epsilonSum hm w ∧ EquivariantWreathPerm.pin hm w = P

theorem apsComplexFinset_def (m p n d : ℕ) :
    apsComplexFinset m p n d =
      (let _ := Classical.propDecidable
      Finset.univ.filter fun P : Finset (WreathElem m n) ↦
        ∃ hm : 0 < m, P.card ≤ d ∧ ∃ w : EquivariantWreathPerm m n,
          p ∣ epsilonSum hm w ∧ EquivariantWreathPerm.pin hm w = P) := rfl

@[simp, grind =] theorem mem_apsComplexFinset_iff {m p n d : ℕ} {P : Finset (WreathElem m n)} :
    P ∈ apsComplexFinset m p n d ↔
      ∃ hm : 0 < m, P.card ≤ d ∧ ∃ w : EquivariantWreathPerm m n,
        p ∣ epsilonSum hm w ∧ EquivariantWreathPerm.pin hm w = P := by
  classical simp [apsComplexFinset]

/-- The finset $\APS(m, p, n) = \APS_{mn}(m, p, n)$ of all admissible pinnacle sets of
`EquivariantWreathPerm m n` realized by witnesses `w` with `p ∣ epsilonSum hm w`. -/
noncomputable def apsComplexAllFinset (m p n : ℕ) : Finset (Finset (WreathElem m n)) :=
  apsComplexFinset m p n (m * n)

theorem apsComplexAllFinset_def (m p n : ℕ) :
    apsComplexAllFinset m p n = apsComplexFinset m p n (m * n) := rfl

@[simp, grind =] theorem mem_apsComplexAllFinset_iff {m p n : ℕ} {P : Finset (WreathElem m n)} :
    P ∈ apsComplexAllFinset m p n ↔
      ∃ hm : 0 < m, ∃ w : EquivariantWreathPerm m n,
        p ∣ epsilonSum hm w ∧ EquivariantWreathPerm.pin hm w = P := by
  rw [apsComplexAllFinset_def, mem_apsComplexFinset_iff]
  refine exists_congr fun hm ↦ ?_
  have hnz : NeZero m := ⟨hm.ne'⟩
  have hle : P.card ≤ m * n := (Finset.card_le_univ P).trans_eq (WreathElem.card_wreathElem m n)
  exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨hle, hw⟩⟩

/-- Monotonicity $\APS_{d_1}(m, p, n) \subseteq \APS_{d_2}(m, p, n)$ for $d_1 \le d_2$. -/
theorem apsComplexFinset_mono {m p n d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    apsComplexFinset m p n d₁ ⊆ apsComplexFinset m p n d₂ :=
  fun _ hP ↦ let ⟨hm, hcard, w, hdvd, hw⟩ := mem_apsComplexFinset_iff.mp hP
    mem_apsComplexFinset_iff.mpr ⟨hm, hcard.trans hd, w, hdvd, hw⟩

/-- The empty set is always admissible in `apsComplexFinset m p n d` whenever `0 < m`. -/
theorem empty_mem_apsComplexFinset {m p n d : ℕ} (hm : 0 < m) :
    (∅ : Finset (WreathElem m n)) ∈ apsComplexFinset m p n d :=
  mem_apsComplexFinset_iff.mpr ⟨hm, by simp, 1, by simp, EquivariantWreathPerm.pin_one hm⟩

/-- Filtration inclusion $\APS_d(m, p, n) \subseteq \APS(m, p, n)$. -/
theorem apsComplexFinset_subset_apsComplexAllFinset (m p n d : ℕ) :
    apsComplexFinset m p n d ⊆ apsComplexAllFinset m p n :=
  fun _ hP ↦ let ⟨hm, _, w, hdvd, hw⟩ := mem_apsComplexFinset_iff.mp hP
    mem_apsComplexAllFinset_iff.mpr ⟨hm, w, hdvd, hw⟩

/-- Inclusion $\APS_d(m, p, n) \subseteq \APS_d(m, n)$. -/
theorem apsComplexFinset_subset_apsFinset (m p n d : ℕ) :
    apsComplexFinset m p n d ⊆ apsFinset m n d :=
  fun _ hP ↦ let ⟨hm, hcard, w, _, hw⟩ := mem_apsComplexFinset_iff.mp hP
    mem_apsFinset_iff.mpr ⟨hm, hcard, w, hw⟩

/-- Inclusion $\APS(m, p, n) \subseteq \APS(m, n)$. -/
theorem apsComplexAllFinset_subset_apsAllFinset (m p n : ℕ) :
    apsComplexAllFinset m p n ⊆ apsAllFinset m n :=
  fun _ hP ↦ let ⟨hm, w, _, hw⟩ := mem_apsComplexAllFinset_iff.mp hP
    mem_apsAllFinset_iff.mpr ⟨hm, w, hw⟩

/-- At `p = 1`, $\APS_d(m, 1, n) = \APS_d(m, n)$. -/
@[simp] theorem apsComplexFinset_one (m n d : ℕ) :
    apsComplexFinset m 1 n d = apsFinset m n d := by
  ext P; simp only [mem_apsComplexFinset_iff, mem_apsFinset_iff, one_dvd, true_and]

/-- At `p = 1`, $\APS(m, 1, n) = \APS(m, n)$. -/
@[simp] theorem apsComplexAllFinset_one (m n : ℕ) :
    apsComplexAllFinset m 1 n = apsAllFinset m n := by
  rw [apsComplexAllFinset_def, apsComplexFinset_one, apsAllFinset_def]

/-- For `(n - 1) / 2 ≤ d`, $\APS_d(m, p, n) = \APS(m, p, n)$. -/
theorem apsComplexFinset_eq_apsComplexAllFinset_of_le {m p n d : ℕ} (hd : (n - 1) / 2 ≤ d) :
    apsComplexFinset m p n d = apsComplexAllFinset m p n := by
  apply Finset.Subset.antisymm (apsComplexFinset_subset_apsComplexAllFinset m p n d)
  intro P hP; rcases mem_apsComplexAllFinset_iff.mp hP with ⟨hm, w, hdvd, rfl⟩
  exact mem_apsComplexFinset_iff.mpr
    ⟨hm, (EquivariantWreathPerm.card_pin_le hm w).trans hd, w, hdvd, rfl⟩

/-- Stabilization of the complex reflection group admissibility filtration:
$\APS_{\lfloor (n - 1) / 2 \rfloor}(m, p, n) = \APS(m, p, n)$. -/
theorem apsComplexFinset_floor_eq_apsComplexAllFinset (m p n : ℕ) :
    apsComplexFinset m p n ((n - 1) / 2) = apsComplexAllFinset m p n :=
  apsComplexFinset_eq_apsComplexAllFinset_of_le le_rfl

/-- For `(n - 1) / 2 < d`, $\APS_d(m, p, n) \setminus
\APS_{\lfloor (n - 1) / 2 \rfloor}(m, p, n) = \emptyset$ (`Arxiv.tex` line 938). -/
theorem apsComplexFinset_sdiff_eq_empty_of_lt {m p n d : ℕ} (hd : (n - 1) / 2 < d) :
    apsComplexFinset m p n d \ apsComplexFinset m p n ((n - 1) / 2) = ∅ := by
  rw [apsComplexFinset_eq_apsComplexAllFinset_of_le hd.le,
    apsComplexFinset_floor_eq_apsComplexAllFinset, Finset.sdiff_self]

/-- The subgroup `imprimitiveWreathSubgroup d p n` of `EquivariantWreathPerm (d * p) n` is normal
when `[NeZero (d * p)]`. -/
instance instNormalImprimitiveWreathSubgroup (d p n : ℕ) [NeZero (d * p)] :
    (imprimitiveWreathSubgroup d p n).Normal := by
  let φ : EquivariantWreathPerm (d * p) n →* ℂˣ :=
    (powMonoidHom d).comp
      ((imprimitiveDiagDetChar (R := ℂ) (ι := Fin n) (d * p)).comp
        (imprimitiveGroupG1MulEquiv (d * p) n).symm.toMonoidHom)
  have hker : imprimitiveWreathSubgroup d p n = φ.ker := by
    ext w
    have hdiv : (d * p) / p = d :=
      Nat.mul_div_cancel d (Nat.pos_of_mul_pos_left (NeZero.pos (d * p)))
    rw [mem_imprimitiveWreathSubgroup_iff,
      show w = imprimitiveGroupG1MulEquiv (d * p) n ((imprimitiveGroupG1MulEquiv (d * p) n).symm w)
        from ((imprimitiveGroupG1MulEquiv (d * p) n).apply_symm_apply w).symm,
      dvd_epsilonSum_iff_mem_imprimitiveGroupG (dvd_mul_left p d), hdiv,
      MulEquiv.apply_symm_apply]
    have hsub := SetLike.ext_iff.mp
      (imprimitiveGroupG_eq_ker_pow_imprimitiveDiagDetChar (R := ℂ) (ι := Fin n) d p)
      ((imprimitiveGroupG1MulEquiv (d * p) n).symm w)
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker] at hsub
    exact hsub
  rw [hker]
  exact MonoidHom.normal_ker φ

/-- Bridge between `apsComplexFinset (d' * p) p n d` and `imprimitiveWreathSubgroup d' p n`. -/
theorem mem_apsComplexFinset_iff_exists_imprimitiveWreathSubgroup {d' p n d : ℕ}
    [NeZero (d' * p)] {P : Finset (WreathElem (d' * p) n)} :
    P ∈ apsComplexFinset (d' * p) p n d ↔
      P.card ≤ d ∧ ∃ w ∈ imprimitiveWreathSubgroup d' p n,
        EquivariantWreathPerm.pin (NeZero.pos (d' * p)) w = P := by
  rw [mem_apsComplexFinset_iff]
  refine ⟨fun ⟨hm, hcard, w, hdvd, hw⟩ ↦
      ⟨hcard, w, mem_imprimitiveWreathSubgroup_iff.mpr hdvd, hw⟩,
    fun ⟨hcard, w, hw_mem, hw⟩ ↦
      ⟨NeZero.pos (d' * p), hcard, w, mem_imprimitiveWreathSubgroup_iff.mp hw_mem, hw⟩⟩

/-- Bridge between `apsComplexFinset (d' * p) p n d` and `imprimitiveGroupG ℂ (Fin n) d' p`. -/
theorem mem_apsComplexFinset_iff_exists_imprimitiveGroupG {d' p n d : ℕ}
    [NeZero (d' * p)] {P : Finset (WreathElem (d' * p) n)} :
    P ∈ apsComplexFinset (d' * p) p n d ↔
      P.card ≤ d ∧ ∃ g : imprimitiveGroupG ℂ (Fin n) d' p,
        EquivariantWreathPerm.pin (NeZero.pos (d' * p))
          (imprimitiveGroupGMulEquiv d' p n g : EquivariantWreathPerm (d' * p) n) = P := by
  rw [mem_apsComplexFinset_iff_exists_imprimitiveWreathSubgroup]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨w, hw_mem, hw⟩
    refine ⟨(imprimitiveGroupGMulEquiv d' p n).symm ⟨w, hw_mem⟩, ?_⟩
    simpa only [MulEquiv.apply_symm_apply] using hw
  · rintro ⟨g, hg⟩
    exact ⟨(imprimitiveGroupGMulEquiv d' p n g : EquivariantWreathPerm (d' * p) n),
      (imprimitiveGroupGMulEquiv d' p n g).2, hg⟩

/-- Repaired inclusion (`\label{eq:nestedgroups}`): if `q ∣ p`, `p ∣ m`, and `0 < m`, then
$G(m, p, n) \le G(m, q, n)$ inside $\mathrm{GL}_n(\mathbb{C})$. -/
theorem imprimitiveGroupG_anti_dvd {m p q n : ℕ} (hqp : q ∣ p) (hpm : p ∣ m) (hm : 0 < m) :
    imprimitiveGroupG ℂ (Fin n) (m / p) p ≤ imprimitiveGroupG ℂ (Fin n) (m / q) q := by
  intro g hg
  rcases mem_imprimitiveGroupG_iff.mp hg with ⟨u, σ, hu_pow, rfl⟩
  have hmp : (m / p) * p = m := Nat.div_mul_cancel hpm
  have hmq : (m / q) * q = m := Nat.div_mul_cancel (hqp.trans hpm)
  have hp_pos : 0 < p := Nat.pos_of_dvd_of_pos hpm hm
  have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hqp hp_pos
  have hdiv_eq : m / q = (m / p) * (p / q) := by
    apply Nat.mul_right_cancel hq_pos
    calc (m / q) * q = m := hmq
      _ = (m / p) * p := hmp.symm
      _ = (m / p) * ((p / q) * q) := by rw [Nat.div_mul_cancel hqp]
      _ = ((m / p) * (p / q)) * q := (mul_assoc _ _ _).symm
  let u' : Fin n → rootsOfUnity ((m / q) * q) ℂ := fun i ↦
    ⟨(u i : ℂˣ), (mem_rootsOfUnity ((m / q) * q) _).mpr <| by
      have hu_i : (u i : ℂˣ) ^ ((m / p) * p) = 1 :=
        (mem_rootsOfUnity ((m / p) * p) _).mp (u i).2
      exact (congrArg ((u i : ℂˣ) ^ ·) (hmq.trans hmp.symm)).trans hu_i⟩
  refine mem_imprimitiveGroupG_iff.mpr ⟨u', σ, ?_, rfl⟩
  change (∏ i : Fin n, (u i : ℂˣ)) ^ (m / q) = 1
  rw [hdiv_eq, pow_mul, hu_pow, one_pow]

/-- Multiplicative equivalence transporting `EquivariantWreathPerm m₁ n` to
`EquivariantWreathPerm m₂ n` along an equality `m₁ = m₂`. -/
noncomputable def equivariantWreathPermCast {m₁ m₂ n : ℕ} (h : m₁ = m₂) :
    EquivariantWreathPerm m₁ n ≃* EquivariantWreathPerm m₂ n :=
  Eq.rec (motive := fun k _ ↦ EquivariantWreathPerm m₁ n ≃* EquivariantWreathPerm k n)
    (MulEquiv.refl _) h

theorem equivariantWreathPermCast_def {m₁ m₂ n : ℕ} (h : m₁ = m₂) :
    equivariantWreathPermCast (n := n) h =
      Eq.rec (motive := fun k _ ↦ EquivariantWreathPerm m₁ n ≃* EquivariantWreathPerm k n)
        (MulEquiv.refl _) h := rfl

@[simp, grind =] theorem equivariantWreathPermCast_rfl {m n : ℕ} :
    equivariantWreathPermCast (n := n) (rfl : m = m) = MulEquiv.refl _ := rfl

@[simp, grind =] theorem epsilonSum_equivariantWreathPermCast {m₁ m₂ n : ℕ} (h : m₁ = m₂)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (w : EquivariantWreathPerm m₁ n) :
    epsilonSum hm₂ (equivariantWreathPermCast h w) = epsilonSum hm₁ w := by
  cases h; simp

/-- Repaired wreath-subgroup inclusion (`\label{eq:nestedgroups}`): if `q ∣ p`, `p ∣ m`, and
`0 < m`, then `imprimitiveWreathSubgroup (m / p) p n` embeds into
`imprimitiveWreathSubgroup (m / q) q n`. -/
theorem imprimitiveWreathSubgroup_anti_dvd {m p q n : ℕ} (hqp : q ∣ p) (hpm : p ∣ m)
    (hm : 0 < m) :
    (@imprimitiveWreathSubgroup (m / p) p n
        ⟨by rw [Nat.div_mul_cancel hpm]; exact hm.ne'⟩).map
      (equivariantWreathPermCast (n := n)
        ((Nat.div_mul_cancel hpm).trans
          (Nat.div_mul_cancel (hqp.trans hpm)).symm)).toMonoidHom ≤
      @imprimitiveWreathSubgroup (m / q) q n
        ⟨by rw [Nat.div_mul_cancel (hqp.trans hpm)]; exact hm.ne'⟩ := by
  rintro w ⟨w₀, hw₀, rfl⟩
  have hnz1 : NeZero ((m / p) * p) := ⟨by rw [Nat.div_mul_cancel hpm]; exact hm.ne'⟩
  have hnz2 : NeZero ((m / q) * q) := ⟨by rw [Nat.div_mul_cancel (hqp.trans hpm)]; exact hm.ne'⟩
  have hm1 : 0 < (m / p) * p := by rw [Nat.div_mul_cancel hpm]; exact hm
  have hm2 : 0 < (m / q) * q := by rw [Nat.div_mul_cancel (hqp.trans hpm)]; exact hm
  rw [SetLike.mem_coe, @mem_imprimitiveWreathSubgroup_iff (m / p) p n hnz1] at hw₀
  rw [@mem_imprimitiveWreathSubgroup_iff (m / q) q n hnz2, MulEquiv.coe_toMonoidHom,
    epsilonSum_equivariantWreathPermCast _ hm1 hm2]
  exact hqp.trans hw₀

/-- Repaired admissibility inclusion (`\label{eq:APSinclusion}`): `q ∣ p` implies
$\APS_d(m, p, n) \subseteq \APS_d(m, q, n)$. -/
theorem apsComplexFinset_anti_dvd {m p q n d : ℕ} (hqp : q ∣ p) :
    apsComplexFinset m p n d ⊆ apsComplexFinset m q n d :=
  fun _ hP ↦ let ⟨hm, hcard, w, hdvd, hw⟩ := mem_apsComplexFinset_iff.mp hP
    mem_apsComplexFinset_iff.mpr ⟨hm, hcard, w, hqp.trans hdvd, hw⟩

/-- Repaired admissibility inclusion: `q ∣ p` implies $\APS(m, p, n) \subseteq \APS(m, q, n)$. -/
theorem apsComplexAllFinset_anti_dvd {m p q n : ℕ} (hqp : q ∣ p) :
    apsComplexAllFinset m p n ⊆ apsComplexAllFinset m q n :=
  apsComplexFinset_anti_dvd hqp

/-- Counterexample for `\label{eq:nestedgroups}` (`Arxiv.tex` lines 921–924):
at $m = 4, q = 2, p = 4, n = 1$, we have $2 \mid 4 \mid 4$, yet $G(4, 2, 1) \not\le G(4, 4, 1)$. -/
theorem source_erratum_nestedgroups_counterexample :
    2 ∣ 4 ∧ 4 ∣ 4 ∧ 0 < 4 ∧
      ¬ (imprimitiveGroupG ℂ (Fin 1) (4 / 2) 2 ≤ imprimitiveGroupG ℂ (Fin 1) (4 / 4) 4) := by
  refine ⟨by decide, by decide, by decide, fun hle ↦ ?_⟩
  let u : Fin 1 → rootsOfUnity ((4 / 2) * 2) ℂ := fun _ ↦
    ⟨(-1 : ℂˣ), (mem_rootsOfUnity ((4 / 2) * 2) (-1)).mpr
      (Units.ext <| by rw [show (4 / 2) * 2 = 4 by decide]; norm_num)⟩
  have hg : monomialLinearEquiv (fun i ↦ (u i : ℂˣ)) (1 : Equiv.Perm (Fin 1)) ∈
      imprimitiveGroupG ℂ (Fin 1) (4 / 2) 2 :=
    mem_imprimitiveGroupG_iff.mpr ⟨u, 1, by
      rw [Fin.prod_univ_one]
      change (-1 : ℂˣ) ^ (4 / 2) = 1
      rw [show 4 / 2 = 2 by decide]; exact Units.ext (by norm_num), rfl⟩
  rcases mem_imprimitiveGroupG_iff.mp (hle hg) with ⟨u', σ', hu', heq⟩
  have hpair := monomialLinearEquiv_injective (R := ℂ) (ι := Fin 1)
    (a₁ := (fun i ↦ (u' i : ℂˣ), σ')) (a₂ := (fun i ↦ (u i : ℂˣ), 1)) heq
  have hu0 : (u' 0 : ℂˣ) = -1 := congr_fun (congr_arg Prod.fst hpair) 0
  have hone : (u' 0 : ℂˣ) ^ 1 = 1 := by
    simpa [Fin.prod_univ_one, show 4 / 4 = 1 by decide] using hu'
  rw [pow_one, hu0] at hone
  have hone' := congrArg Units.val hone
  norm_num at hone'

/-- Counterexample for `\label{eq:APSinclusion}` (`Arxiv.tex` lines 934–937):
at $m = 4, q = 2, p = 4, n = 5, d = 2$, $P = \{\xi^2(1), \xi^3(3)\}$ lies in
$\APS_2(4, 2, 5) \setminus \APS_2(4, 4, 5)$. -/
theorem source_erratum_APSinclusion_counterexample :
    let P : Finset (WreathElem 4 5) := {WreathElem.mk 2 0, WreathElem.mk 3 2}
    2 ∣ 4 ∧ 4 ∣ 4 ∧ P ∈ apsComplexFinset 4 2 5 2 ∧ P ∉ apsComplexFinset 4 4 5 2 := by
  have hm : 0 < 4 := by decide
  let P : Finset (WreathElem 4 5) := {WreathElem.mk 2 0, WreathElem.mk 3 2}
  let exp5 : Fin 5 → Fin 4 := fun k ↦ match k.val with | 1 => 2 | _ => 3
  let crd5 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
  let f : Fin 5 → WreathElem 4 5 := fun k ↦ WreathElem.mk (exp5 k) (crd5 k)
  have hf : Function.Injective fun k ↦ (f k).coordOf := fun k₁ k₂ h ↦
    crd5.injective (by simpa only [f, WreathElem.coordOf_mk hm] using h)
  let w₀ := EquivariantWreathPerm.ofBaseFn hm f hf
  have hw₀_apply : ∀ k : Fin 5, w₀.1 (WreathElem.baseElem hm k) = f k :=
    fun k ↦ ofBaseFn_apply_baseElem hm f hf k
  have hpeak : ∀ k : Fin 5,
      EquivariantWreathPerm.IsPeakAt hm w₀ k ↔ k.val = 1 ∨ k.val = 3 := fun k ↦ by
    rw [EquivariantWreathPerm.isPeakAt_iff]
    fin_cases k <;> simp only [hw₀_apply, f, WreathElem.mk_lt_mk_iff hm] <;> decide
  have hcrd1 : crd5 1 = 0 := by decide
  have hcrd3 : crd5 3 = 2 := by decide
  have hw₀_pin : EquivariantWreathPerm.pin hm w₀ = P := by
    ext z; rw [EquivariantWreathPerm.mem_pin_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, rfl⟩
      rcases (hpeak k).mp hk with h | h
      · have hk1 : k = 1 := Fin.ext h; rw [hk1, hw₀_apply]; simp [P, f, exp5, hcrd1]
      · have hk3 : k = 3 := Fin.ext h; rw [hk3, hw₀_apply]; simp [P, f, exp5, hcrd3]
    · intro hz; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨1, (hpeak 1).mpr (Or.inl rfl), by rw [hw₀_apply]; simp [f, exp5, hcrd1]⟩
      · exact ⟨3, (hpeak 3).mpr (Or.inr rfl), by rw [hw₀_apply]; simp [f, exp5, hcrd3]⟩
  have heps : epsilonSum hm w₀ = 14 := by
    rw [epsilonSum_def]; simp_rw [hw₀_apply, f, WreathElem.expOf_mk hm]; decide
  refine ⟨by decide, by decide,
    mem_apsComplexFinset_iff.mpr ⟨hm, Finset.card_le_two, w₀, by rw [heps]; decide, hw₀_pin⟩,
    ?_⟩
  intro hmem
  rcases mem_apsComplexFinset_iff.mp hmem with ⟨hm', _, w, hdvd, hw⟩
  have h1 : WreathElem.mk (3 : Fin 4) (2 : Fin 5) ∈ EquivariantWreathPerm.pin hm' w := by
    rw [hw]; simp
  have h2 : WreathElem.mk (2 : Fin 4) (0 : Fin 5) ∈ EquivariantWreathPerm.pin hm' w := by
    rw [hw]; simp
  rcases (EquivariantWreathPerm.mem_pin_iff hm' w _).mp h1 with ⟨k₁, hk₁, hwk₁⟩
  rcases (EquivariantWreathPerm.mem_pin_iff hm' w _).mp h2 with ⟨k₂, hk₂, hwk₂⟩
  rcases (EquivariantWreathPerm.isPeakAt_iff hm' w k₁).mp hk₁ with ⟨hk₁_pos, hk₁_lt, hl₁, hr₁⟩
  rcases (EquivariantWreathPerm.isPeakAt_iff hm' w k₂).mp hk₂ with ⟨hk₂_pos, hk₂_lt, hl₂, hr₂⟩
  rw [hwk₁] at hl₁ hr₁; rw [hwk₂] at hl₂ hr₂
  have hlt_exp3 : ∀ z : WreathElem 4 5, z < WreathElem.mk 3 2 → z.expOf.val = 3 := fun z hz ↦ by
    rw [← WreathElem.mk_expOf_coordOf hm' z, WreathElem.mk_lt_mk_iff hm'] at hz
    rcases hz with h | ⟨h, _⟩ <;> omega
  have hlt_exp2 : ∀ z : WreathElem 4 5, z < WreathElem.mk 2 0 →
      z.expOf.val = 2 ∨ z.expOf.val = 3 := fun z hz ↦ by
    rw [← WreathElem.mk_expOf_coordOf hm' z, WreathElem.mk_lt_mk_iff hm'] at hz
    rcases hz with h | ⟨h, _⟩ <;> omega
  have hexp_k₁ : (w.1 (WreathElem.baseElem hm' k₁)).expOf.val = 3 := by
    rw [hwk₁, WreathElem.expOf_mk hm']; rfl
  have hexp_k₂ : (w.1 (WreathElem.baseElem hm' k₂)).expOf.val = 2 := by
    rw [hwk₂, WreathElem.expOf_mk hm']; rfl
  have he_l₁ := hlt_exp3 _ hl₁; have he_r₁ := hlt_exp3 _ hr₁
  have he_l₂ := hlt_exp2 _ hl₂; have he_r₂ := hlt_exp2 _ hr₂
  have hne : k₁.val ≠ k₂.val := fun h ↦ by
    have hk : k₁ = k₂ := Fin.ext h; rw [hk, hexp_k₂] at hexp_k₁; omega
  have hnot_l : k₂.val ≠ k₁.val - 1 := fun h ↦ by
    have hk : k₂ = ⟨k₁.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₁.isLt⟩ := Fin.ext h
    rw [hk, he_l₁] at hexp_k₂; omega
  have hnot_r : k₂.val ≠ k₁.val + 1 := fun h ↦ by
    have hk : k₂ = ⟨k₁.val + 1, hk₁_lt⟩ := Fin.ext h; rw [hk, he_r₁] at hexp_k₂; omega
  have hcases : (k₁ = 1 ∧ k₂ = 3) ∨ (k₁ = 3 ∧ k₂ = 1) := by
    rcases (by omega : (k₁.val = 1 ∧ k₂.val = 3) ∨ (k₁.val = 3 ∧ k₂.val = 1)) with
      ⟨h1v, h2v⟩ | ⟨h1v, h2v⟩
    · exact Or.inl ⟨Fin.ext h1v, Fin.ext h2v⟩
    · exact Or.inr ⟨Fin.ext h1v, Fin.ext h2v⟩
  have hsum : epsilonSum hm' w = 13 ∨ epsilonSum hm' w = 14 := by
    rw [epsilonSum_def, Fin.sum_univ_five]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have he0 : (w.1 (WreathElem.baseElem hm' 0)).expOf.val = 3 := he_l₁
      have he2 : (w.1 (WreathElem.baseElem hm' 2)).expOf.val = 3 := he_r₁
      have he4 : (w.1 (WreathElem.baseElem hm' 4)).expOf.val = 2 ∨
          (w.1 (WreathElem.baseElem hm' 4)).expOf.val = 3 := he_r₂
      omega
    · have he2 : (w.1 (WreathElem.baseElem hm' 2)).expOf.val = 3 := he_l₁
      have he4 : (w.1 (WreathElem.baseElem hm' 4)).expOf.val = 3 := he_r₁
      have he0 : (w.1 (WreathElem.baseElem hm' 0)).expOf.val = 2 ∨
          (w.1 (WreathElem.baseElem hm' 0)).expOf.val = 3 := he_l₂
      omega
  rcases hsum with h13 | h14
  · rw [h13] at hdvd; revert hdvd; decide
  · rw [h14] at hdvd; revert hdvd; decide

end ComplexAPSAndInclusions

section EpsilonRange

/-- If the norm coordinate of `w.1 (baseElem hm k)` lies in `wNormSet P` for a witness `w` of `P`,
then `k` is a peak position of `w` and `w.1 (baseElem hm k) ∈ P`. -/
theorem isPeakAt_of_coordOf_mem_wNormSet {m n : ℕ} (hm : 0 < m)
    {P : Finset (WreathElem m n)} {w : EquivariantWreathPerm m n}
    (hw : EquivariantWreathPerm.pin hm w = P) {k : Fin n}
    (hk : (w.1 (WreathElem.baseElem hm k)).coordOf ∈ wNormSet P) :
    EquivariantWreathPerm.IsPeakAt hm w k ∧ w.1 (WreathElem.baseElem hm k) ∈ P := by
  rcases mem_wNormSet_iff.mp hk with ⟨z, hzP, hzcoord⟩
  have hz_pin : z ∈ EquivariantWreathPerm.pin hm w := hw.symm ▸ hzP
  rcases (EquivariantWreathPerm.mem_pin_iff hm w z).mp hz_pin with ⟨j, hj, rfl⟩
  rcases EquivariantWreathPerm.injective_coordOf_apply_baseElem hm w hzcoord with rfl
  exact ⟨hj, hzP⟩

/-- Peak-position count and sum of peak root exponents for a witness `w` of `P`. -/
theorem sum_peak_expOf_eq {m n : ℕ} (hm : 0 < m) {P : Finset (WreathElem m n)}
    {w : EquivariantWreathPerm m n} (hw : EquivariantWreathPerm.pin hm w = P) :
    (Finset.univ.filter fun k : Fin n ↦ EquivariantWreathPerm.IsPeakAt hm w k).card = P.card ∧
      ∑ k ∈ Finset.univ.filter fun k : Fin n ↦ EquivariantWreathPerm.IsPeakAt hm w k,
        (w.1 (WreathElem.baseElem hm k)).expOf.val = ∑ z ∈ P, z.expOf.val := by
  let S := Finset.univ.filter fun k : Fin n ↦ EquivariantWreathPerm.IsPeakAt hm w k
  have hinj : Function.Injective fun k : Fin n ↦ w.1 (WreathElem.baseElem hm k) :=
    fun k₁ k₂ h ↦ EquivariantWreathPerm.injective_coordOf_apply_baseElem hm w
      (congrArg WreathElem.coordOf h)
  have himg : S.image (fun k : Fin n ↦ w.1 (WreathElem.baseElem hm k)) = P := by
    rw [← hw, EquivariantWreathPerm.pin_def]
  exact ⟨by rw [← himg, Finset.card_image_of_injective _ hinj],
    by rw [← himg, Finset.sum_image fun k₁ _ k₂ _ h ↦ hinj h]⟩

/-- Root-exponent sum upper bound (`\label{lem:epsilon-range}`): every witness `w` of
$P \in \APS(m, n)$ satisfies $\varepsilon_w \le \varepsilon_{\omega_P}$. -/
theorem epsilonSum_le_epsilonSum_canonicalWitness {m n : ℕ} (hm : 0 < m)
    {P : Finset (WreathElem m n)} (hP : P ∈ apsAllFinset m n)
    (w : EquivariantWreathPerm m n) (hw : EquivariantWreathPerm.pin hm w = P) :
    epsilonSum hm w ≤ epsilonSum hm (canonicalWitness hm P hP) := by
  rw [epsilonSum_canonicalWitness hm P hP, epsilonSum_def]
  let S := Finset.univ.filter fun k : Fin n ↦ EquivariantWreathPerm.IsPeakAt hm w k
  obtain ⟨hScard, hSsum⟩ := sum_peak_expOf_eq hm hw
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin n ↦ EquivariantWreathPerm.IsPeakAt hm w k)
    (fun k : Fin n ↦ (w.1 (WreathElem.baseElem hm k)).expOf.val)]
  have hnonpeak : ∑ k ∈ Finset.univ.filter
      (fun k : Fin n ↦ ¬ EquivariantWreathPerm.IsPeakAt hm w k),
        (w.1 (WreathElem.baseElem hm k)).expOf.val ≤ (n - P.card) * (m - 1) := by
    calc _ ≤ ∑ _k ∈ (Finset.univ.filter
        fun k : Fin n ↦ ¬ EquivariantWreathPerm.IsPeakAt hm w k), (m - 1) :=
        Finset.sum_le_sum fun k _ ↦
          Nat.le_sub_one_of_lt (w.1 (WreathElem.baseElem hm k)).expOf.isLt
      _ = (Finset.univ.filter
          (fun k : Fin n ↦ ¬ EquivariantWreathPerm.IsPeakAt hm w k)).card * (m - 1) := by
        rw [Finset.sum_const, smul_eq_mul]
      _ = (n - P.card) * (m - 1) := by
        have hScard_le : S.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        have hcompl : (Finset.univ.filter
            (fun k : Fin n ↦ ¬ EquivariantWreathPerm.IsPeakAt hm w k)).card + S.card = n := by
          rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin, Nat.sub_add_cancel hScard_le]
        have hnp_card : (Finset.univ.filter
            (fun k : Fin n ↦ ¬ EquivariantWreathPerm.IsPeakAt hm w k)).card = n - P.card := by
          dsimp only [S] at hcompl; rw [hScard] at hcompl; omega
        rw [hnp_card]
  rw [hSsum]
  exact Nat.add_le_add_left hnonpeak _

/-- Preserving V-shaped monotonicity on a non-peak interval `[a, b]` beneath adjacent peaks
leaves `EquivariantWreathPerm.pin` unchanged. -/
theorem pin_eq_of_vShape_on_interval {m n : ℕ} (hm : 0 < m)
    (w : EquivariantWreathPerm m n) {a b m₀ : Fin n}
    (v' : Fin n → WreathElem m n) (hinj : Function.Injective fun k ↦ (v' k).coordOf)
    (houtside : ∀ k : Fin n, k < a ∨ b < k → v' k = w.1 (WreathElem.baseElem hm k))
    (hnp_I : ∀ k : Fin n, a ≤ k → k ≤ b → ¬ EquivariantWreathPerm.IsPeakAt hm w k)
    (hleft : 0 < a.val →
      v' a < w.1 (WreathElem.baseElem hm ⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩)
        ∧ EquivariantWreathPerm.IsPeakAt hm w
          ⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩)
    (hright : ∀ hb : b.val + 1 < n,
      v' b < w.1 (WreathElem.baseElem hm ⟨b.val + 1, hb⟩) ∧
        EquivariantWreathPerm.IsPeakAt hm w ⟨b.val + 1, hb⟩)
    (hdec : ∀ k₁ k₂ : Fin n, a ≤ k₁ → k₁ < k₂ → k₂ ≤ m₀ → v' k₂ < v' k₁)
    (hinc : ∀ k₁ k₂ : Fin n, m₀ ≤ k₁ → k₁ < k₂ → k₂ ≤ b → v' k₁ < v' k₂) :
    EquivariantWreathPerm.pin hm (EquivariantWreathPerm.ofBaseFn hm v' hinj) =
      EquivariantWreathPerm.pin hm w := by
  let w' := EquivariantWreathPerm.ofBaseFn hm v' hinj
  have hw'_apply : ∀ k : Fin n, w'.1 (WreathElem.baseElem hm k) = v' k :=
    fun k ↦ ofBaseFn_apply_baseElem hm v' hinj k
  have hpeak_iff : ∀ k : Fin n,
      EquivariantWreathPerm.IsPeakAt hm w' k ↔ EquivariantWreathPerm.IsPeakAt hm w k := by
    intro k
    by_cases hk_lt : k < a
    · have hk_val : k.val < a.val := hk_lt
      by_cases hadj : k.val + 1 = a.val
      · have ha0 : 0 < a.val := by omega
        let a' : Fin n := ⟨a.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt⟩
        have ha'_lt : a' < a := Fin.mk_lt_mk.mpr (by omega)
        have hka' : k = a' := Fin.ext (by change k.val = a.val - 1; omega)
        rw [hka']
        obtain ⟨hva, hpa⟩ := hleft ha0
        refine ⟨fun _ ↦ hpa, fun _ ↦ ?_⟩
        rcases (EquivariantWreathPerm.isPeakAt_iff hm w a').mp hpa with ⟨h0, hlt, hl, -⟩
        refine (EquivariantWreathPerm.isPeakAt_iff hm w' a').mpr ⟨h0, hlt, ?_, ?_⟩
        · let a'' : Fin n := ⟨a'.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a'.isLt⟩
          have ha''_lt : a'' < a := lt_trans (Fin.mk_lt_mk.mpr (by
            change a'.val - 1 < a'.val; omega)) ha'_lt
          rw [hw'_apply, hw'_apply, houtside a'' (Or.inl ha''_lt), houtside a' (Or.inl ha'_lt)]
          exact hl
        · have ha_eq : (⟨a'.val + 1, hlt⟩ : Fin n) = a := Fin.ext (by
            change a.val - 1 + 1 = a.val; omega)
          rw [hw'_apply, hw'_apply, ha_eq, houtside a' (Or.inl ha'_lt)]
          exact hva
      · rw [EquivariantWreathPerm.isPeakAt_iff, EquivariantWreathPerm.isPeakAt_iff]
        refine and_congr_right fun _ ↦ exists_congr fun hlt ↦ ?_
        have h1 : (⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin n) < a :=
          Fin.mk_lt_mk.mpr (by omega)
        have h2 : (⟨k.val + 1, hlt⟩ : Fin n) < a := Fin.mk_lt_mk.mpr (by omega)
        rw [hw'_apply, hw'_apply, hw'_apply, houtside _ (Or.inl h1), houtside _ (Or.inl hk_lt),
          houtside _ (Or.inl h2)]
    · by_cases hk_gt : b < k
      · have hk_val : b.val < k.val := hk_gt
        by_cases hadj : b.val + 1 = k.val
        · have hb1 : b.val + 1 < n := by omega
          let b' : Fin n := ⟨b.val + 1, hb1⟩
          have hb'_gt : b < b' := Fin.mk_lt_mk.mpr (by omega)
          have hkb' : k = b' := Fin.ext (by change k.val = b.val + 1; omega)
          rw [hkb']
          obtain ⟨hvb, hpb⟩ := hright hb1
          refine ⟨fun _ ↦ hpb, fun _ ↦ ?_⟩
          rcases (EquivariantWreathPerm.isPeakAt_iff hm w b').mp hpb with ⟨h0, hlt, -, hr⟩
          refine (EquivariantWreathPerm.isPeakAt_iff hm w' b').mpr ⟨h0, hlt, ?_, ?_⟩
          · have hb_eq : (⟨b'.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) b'.isLt⟩ : Fin n) =
                b := Fin.ext (by change b.val + 1 - 1 = b.val; omega)
            rw [hw'_apply, hw'_apply, hb_eq, houtside b' (Or.inr hb'_gt)]
            exact hvb
          · let b'' : Fin n := ⟨b'.val + 1, hlt⟩
            have hb''_gt : b < b'' :=
              lt_trans hb'_gt (Fin.mk_lt_mk.mpr (by change b'.val < b'.val + 1; omega))
            rw [hw'_apply, hw'_apply, houtside b'' (Or.inr hb''_gt), houtside b' (Or.inr hb'_gt)]
            exact hr
        · rw [EquivariantWreathPerm.isPeakAt_iff, EquivariantWreathPerm.isPeakAt_iff]
          refine and_congr_right fun _ ↦ exists_congr fun hlt ↦ ?_
          have h1 : b < (⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin n) :=
            Fin.mk_lt_mk.mpr (by omega)
          have h2 : b < (⟨k.val + 1, hlt⟩ : Fin n) := Fin.mk_lt_mk.mpr (by omega)
          rw [hw'_apply, hw'_apply, hw'_apply, houtside _ (Or.inr h1), houtside _ (Or.inr hk_gt),
            houtside _ (Or.inr h2)]
      · have hka : a ≤ k := not_lt.mp hk_lt
        have hkb : k ≤ b := not_lt.mp hk_gt
        refine ⟨fun hpk ↦ False.elim ?_, fun hpk ↦ False.elim (hnp_I k hka hkb hpk)⟩
        rcases (EquivariantWreathPerm.isPeakAt_iff hm w' k).mp hpk with ⟨hk0, hk1, hl, hr⟩
        rw [hw'_apply, hw'_apply] at hl hr
        rcases le_total k m₀ with hkm | hmk
        · by_cases hak : a < k
          · let p : Fin n := ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
            have hp_lt : v' k < v' p := hdec p k (Fin.le_def.mpr (by
              have : a.val < k.val := hak; change a.val ≤ k.val - 1; omega))
              (Fin.lt_def.mpr (by change k.val - 1 < k.val; omega)) hkm
            exact lt_asymm hl hp_lt
          · have hka_eq : k = a := le_antisymm (not_lt.mp hak) hka
            subst hka_eq
            have hlt_a := (hleft hk0).1
            rw [← houtside _ (Or.inl (Fin.mk_lt_mk.mpr (by omega)))] at hlt_a
            exact lt_asymm hl hlt_a
        · by_cases hkb' : k < b
          · let s : Fin n := ⟨k.val + 1, hk1⟩
            have hs_lt : v' k < v' s := hinc k s hmk
              (Fin.lt_def.mpr (by change k.val < k.val + 1; omega))
              (Fin.le_def.mpr (by have : k.val < b.val := hkb'; change k.val + 1 ≤ b.val; omega))
            exact lt_asymm hr hs_lt
          · have hkb_eq : k = b := le_antisymm hkb (not_lt.mp hkb')
            subst hkb_eq
            have hlt_b := (hright hk1).1
            rw [← houtside _ (Or.inr (Fin.mk_lt_mk.mpr (by omega)))] at hlt_b
            exact lt_asymm hr hlt_b
  ext z
  rw [EquivariantWreathPerm.mem_pin_iff, EquivariantWreathPerm.mem_pin_iff]
  refine exists_congr fun k ↦ ?_
  rw [hpeak_iff k]
  refine and_congr_right fun hpk ↦ ?_
  have hk_out : k < a ∨ b < k := by
    by_contra hnot
    exact hnp_I k (not_lt.mp (fun h ↦ hnot (Or.inl h))) (not_lt.mp (fun h ↦ hnot (Or.inr h))) hpk
  rw [hw'_apply, houtside k hk_out]


end EpsilonRange

end Papers.arxiv_2510_03580
