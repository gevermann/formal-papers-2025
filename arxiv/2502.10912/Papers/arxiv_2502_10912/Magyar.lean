/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Colarusso, Sam Evens, "Orbits on a
   product of two flags and a line and the Bruhat order, I", arXiv:2502.10912v2,
   https://arxiv.org/abs/2502.10912, DOI: https://doi.org/10.1016/j.jpaa.2025.108100. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10912.Prelim
public import Papers.arxiv_2502_10912.PartialPerm

/-!
# Magyar's Parametrization of $B$-Orbits and Strict Partial Permutations

Magyar's parametrization of $B$-orbits on $\mathrm{Fl}_n \times \mathbb{P}^{n-1}$ by decorated
permutations (Definition 3.7, Theorem 3.8), the induced parametrization of
$S_i$-orbits on $\mathrm{Fl}_n$ by $i$-decorated permutations (Notation 3.9,
Equation (3.4)) via an explicit upper-triangular transport matrix, and the bijection
with strict partial permutations (Proposition 4.13) from
Colarusso--Evens (`arXiv:2502.10912v2`), over an arbitrary field $K$.

## Main declarations

* `DecoratedPerm`, `sumStdBasis`, `decoratedLine`, `magyarBorelOrb`, `magyarBorelOrbQuot`.
* `borelInterConjBorel`, `mem_stabilizer_borel_permFlag_iff`, `magyarEquivBorelFlagProjOrb`,
  `existsUnique_decoratedPerm_borelFlagProjOrb`.
* `DecoratedPermAt`, `mem_borelLineOrb_decoratedLine_iff`, `lineToStdBasisGL`, `magyarStabOrbQuot`.
* `decoratedPermEquivStrictPartialPerm`, `borelFlagProjOrbEquivStrictPartialPerm`,
  `card_borelFlagProjOrb_eq_card_strictPartialPerm`.

## Source correspondence

Source file: `Sinew.tex` (`arXiv:2502.10912v2`):

* Definition 3.7: `DecoratedPerm`, `sumStdBasis`, `decoratedLine`, `magyarBorelOrb`,
  `magyarBorelOrbQuot`.
* Theorem 3.8: `borelInterConjBorel`, `mem_stabilizer_borel_permFlag_iff`,
  `magyarEquivBorelFlagProjOrb`, `existsUnique_decoratedPerm_borelFlagProjOrb`.
* Notation 3.9, Equation (3.4): `DecoratedPermAt`,
  `mem_borelLineOrb_decoratedLine_iff`, `lineToStdBasisGL`, `magyarStabOrbQuot`.
* Proposition 4.13: `decoratedPermEquivStrictPartialPerm`,
  `borelFlagProjOrbEquivStrictPartialPerm`, `card_borelFlagProjOrb_eq_card_strictPartialPerm`.
-/

public section

open scoped Finset Papers.arxiv_2502_10912

namespace Papers.arxiv_2502_10912

open Matrix Module Module.CompleteFlag

/-! ### Decorated permutations (Definition 3.7) -/

/-- Definition 3.7: a decorated permutation $(w, \Delta)$ of `Fin n`, with
$\Delta$ nonempty and $w^{-1}$ strictly decreasing on $\Delta$. -/
abbrev DecoratedPerm (n : ℕ) : Type :=
  {p : Equiv.Perm (Fin n) × Finset (Fin n) //
    p.2.Nonempty ∧ StrictAntiOn (⇑p.1⁻¹) (p.2 : Set (Fin n))}

namespace DecoratedPerm
variable {n : ℕ}
/-- Construct a `DecoratedPerm n` from `(w, Δ)`, nonemptiness, and strict decrease of `w⁻¹`. -/
abbrev mk (w : Equiv.Perm (Fin n)) (Δ : Finset (Fin n)) (hΔ : Δ.Nonempty)
    (hanti : StrictAntiOn (⇑w⁻¹) (Δ : Set (Fin n))) : DecoratedPerm n := ⟨(w, Δ), hΔ, hanti⟩
/-- The underlying permutation $w \in \mathfrak{S}_n$. -/
abbrev perm (p : DecoratedPerm n) : Equiv.Perm (Fin n) := p.1.1
/-- The underlying nonempty subset $\Delta \subseteq \mathrm{Fin}\,n$. -/
abbrev subset (p : DecoratedPerm n) : Finset (Fin n) := p.1.2
/-- The subset $\Delta$ of a decorated permutation is nonempty. -/
theorem nonempty (p : DecoratedPerm n) : p.subset.Nonempty := p.2.1
/-- The inverse permutation $w^{-1}$ is strictly decreasing on $\Delta$. -/
theorem strictAntiOn (p : DecoratedPerm n) :
    StrictAntiOn (⇑p.perm⁻¹) (p.subset : Set (Fin n)) := p.2.2
/-- Extensionality for decorated permutations. -/
theorem ext {p₁ p₂ : DecoratedPerm n} (hw : p₁.perm = p₂.perm) (hΔ : p₁.subset = p₂.subset) :
    p₁ = p₂ := Subtype.ext (Prod.ext hw hΔ)
end DecoratedPerm

/-! ### Orbit vectors $v_\Delta$, lines $[v_\Delta]$, and $B$-orbits $\mathcal{O}_{(w,\Delta)}$ -/

section OrbitVectors
variable (K : Type*) [Field K] {n : ℕ}

/-- The indicator vector $v_\Delta = \sum_{j \in \Delta} e_j \in K^n$. -/
def sumStdBasis (Δ : Finset (Fin n)) : Fin n → K := fun j ↦ if j ∈ Δ then 1 else 0

/-- Coordinate evaluation of `sumStdBasis`. -/
@[simp, grind =]
theorem sumStdBasis_apply (Δ : Finset (Fin n)) (j : Fin n) :
    sumStdBasis K Δ j = if j ∈ Δ then 1 else 0 := by rfl

/-- The vector $v_\Delta$ is nonzero whenever $\Delta$ is nonempty. -/
theorem sumStdBasis_ne_zero {Δ : Finset (Fin n)} (hΔ : Δ.Nonempty) : sumStdBasis K Δ ≠ 0 := by
  obtain ⟨j, hj⟩ := hΔ; intro h; have hj0 := congrFun h j; simp [sumStdBasis_apply, hj] at hj0

/-- Expansion `sumStdBasis K Δ = ∑ j ∈ Δ, Pi.single j 1`. -/
theorem sumStdBasis_eq_sum (Δ : Finset (Fin n)) :
    sumStdBasis K Δ = ∑ j ∈ Δ, Pi.single j (1 : K) := by
  ext r; rw [Finset.sum_apply, sumStdBasis_apply]
  by_cases hr : r ∈ Δ
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_single r (fun j _ hjr ↦ by simp [Pi.single_eq_of_ne hjr.symm])
      (fun h ↦ (h hr).elim), Pi.single_eq_same]
  · simp only [hr, ↓reduceIte]
    exact (Finset.sum_eq_zero fun j hj ↦
      Pi.single_eq_of_ne (fun h ↦ hr (by subst h; exact hj)) _).symm

/-- The projective line $[v_\Delta] \in \mathbb{P}(K^n)$. -/
def decoratedLine {Δ : Finset (Fin n)} (hΔ : Δ.Nonempty) : Projectivization K (Fin n → K) :=
  Projectivization.mk K (sumStdBasis K Δ) (sumStdBasis_ne_zero K hΔ)

/-- Definitional unfolding of `decoratedLine`. -/
theorem decoratedLine_def {Δ : Finset (Fin n)} (hΔ : Δ.Nonempty) :
    decoratedLine K hΔ = Projectivization.mk K (sumStdBasis K Δ) (sumStdBasis_ne_zero K hΔ) := by
  rfl

/-- The $B$-orbit $\mathcal{O}_{(w,\Delta)} = B \cdot (w \cdot \mathcal{E}, [v_\Delta])$. -/
noncomputable def magyarBorelOrb (p : DecoratedPerm n) :
    Set (CompleteFlag K n (Fin n → K) × Projectivization K (Fin n → K)) :=
  MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
    (TauCeti.permutationGL (k := K) p.perm • stdCompleteFlag K n, decoratedLine K p.nonempty)

/-- Definitional unfolding of `magyarBorelOrb`. -/
theorem magyarBorelOrb_def (p : DecoratedPerm n) :
    magyarBorelOrb K p = MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
      (TauCeti.permutationGL (k := K) p.perm • stdCompleteFlag K n,
        decoratedLine K p.nonempty) := by rfl

/-- The orbit quotient class of $(w \cdot \mathcal{E}, [v_\Delta])$ in
$B \backslash (\mathrm{Fl}_n(K^n) \times \mathbb{P}(K^n))$. -/
noncomputable def magyarBorelOrbQuot (p : DecoratedPerm n) :
    MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K)
      (CompleteFlag K n (Fin n → K) × Projectivization K (Fin n → K)) :=
  Quotient.mk''
    (TauCeti.permutationGL (k := K) p.perm • stdCompleteFlag K n, decoratedLine K p.nonempty)

/-- Definitional unfolding of `magyarBorelOrbQuot`. -/
theorem magyarBorelOrbQuot_def (p : DecoratedPerm n) :
    magyarBorelOrbQuot K p = Quotient.mk''
      (TauCeti.permutationGL (k := K) p.perm • stdCompleteFlag K n,
        decoratedLine K p.nonempty) := by rfl
end OrbitVectors

/-! ### The stabilizer $B \cap w B w^{-1} = \mathrm{Stab}_B(w \cdot \mathcal{E})$ -/

section BorelInterConjBorel
variable (K : Type*) [Field K] {n : ℕ}

/-- The stabilizer subgroup $B \cap w B w^{-1} = \mathrm{Stab}_B(w \cdot \mathcal{E})$. -/
noncomputable def borelInterConjBorel (w : Equiv.Perm (Fin n)) : Subgroup (GL (Fin n) K) :=
  TauCeti.upperTriangularGroup (Fin n) K ⊓
    MulAction.stabilizer (GL (Fin n) K)
      (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n)

private theorem permFlag_smul_eq_iff (w : Equiv.Perm (Fin n)) {g : GL (Fin n) K} :
    g • (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) =
        TauCeti.permutationGL (k := K) w • stdCompleteFlag K n ↔
      ∀ r c : Fin n, w⁻¹ c < w⁻¹ r → (g : Matrix (Fin n) (Fin n) K) r c = 0 := by
  have hstab : g • (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) =
      TauCeti.permutationGL (k := K) w • stdCompleteFlag K n ↔
      (TauCeti.permutationGL (k := K) w)⁻¹ * g * TauCeti.permutationGL (k := K) w ∈
        TauCeti.upperTriangularGroup (Fin n) K := by
    rw [← stabilizer_stdCompleteFlag, MulAction.mem_stabilizer_iff]
    exact ⟨fun h ↦ by rw [mul_assoc, mul_smul, mul_smul, h, inv_smul_smul], fun h ↦ by
      simpa [mul_smul] using congrArg (TauCeti.permutationGL (k := K) w • ·) h⟩
  rw [hstab, TauCeti.UpperTriangularGroup.mem_iff]
  refine ⟨fun h r c hcr ↦ ?_, fun h r c hcr ↦ ?_⟩
  · have h1 := h (i := w⁻¹ r) (j := w⁻¹ c) hcr
    rw [TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply (k := K) w g] at h1
    simpa using h1
  · rw [TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply (k := K) w g]
    exact h (w r) (w c) (by simpa using hcr)

/-- Identification of `borelInterConjBorel K w` with $B \cap w B w^{-1}$. -/
theorem borelInterConjBorel_eq_inf_map_conj (w : Equiv.Perm (Fin n)) :
    borelInterConjBorel K w = TauCeti.upperTriangularGroup (Fin n) K ⊓
      (TauCeti.upperTriangularGroup (Fin n) K).map
        (MulAut.conj (TauCeti.permutationGL (k := K) w)).toMonoidHom := by
  ext g; simp only [borelInterConjBorel, Subgroup.mem_inf, MulAction.mem_stabilizer_iff,
    Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine and_congr_right fun _ ↦ ⟨fun hg ↦ ⟨(TauCeti.permutationGL (k := K) w)⁻¹ * g *
      TauCeti.permutationGL (k := K) w, by
        rw [← stabilizer_stdCompleteFlag, MulAction.mem_stabilizer_iff, mul_assoc, mul_smul,
          mul_smul, hg, inv_smul_smul], by group⟩, fun ⟨b, hb, hbg⟩ ↦ by
    have hbfix : b • stdCompleteFlag K n = stdCompleteFlag K n :=
      MulAction.mem_stabilizer_iff.1 ((stabilizer_stdCompleteFlag K n).symm ▸ hb)
    rw [← hbg]; simp only [mul_smul, inv_smul_smul, hbfix]⟩

/-- Matrix-entry characterization of `borelInterConjBorel K w`. -/
theorem mem_borelInterConjBorel_iff (w : Equiv.Perm (Fin n)) {b : GL (Fin n) K} :
    b ∈ borelInterConjBorel K w ↔ b ∈ TauCeti.upperTriangularGroup (Fin n) K ∧
      ∀ r c : Fin n, w⁻¹ c < w⁻¹ r → (b : Matrix (Fin n) (Fin n) K) r c = 0 := by
  rw [borelInterConjBorel, Subgroup.mem_inf, MulAction.mem_stabilizer_iff, permFlag_smul_eq_iff]

/-- Matrix-entry characterization of $\mathrm{Stab}_B(w \cdot \mathcal{E})$. -/
theorem mem_stabilizer_borel_permFlag_iff (w : Equiv.Perm (Fin n)) {b : GL (Fin n) K} :
    (b ∈ TauCeti.upperTriangularGroup (Fin n) K ∧
        b • (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) =
          TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) ↔
      b ∈ TauCeti.upperTriangularGroup (Fin n) K ∧
        ∀ r c : Fin n, w⁻¹ c < w⁻¹ r → (b : Matrix (Fin n) (Fin n) K) r c = 0 :=
  and_congr_right fun _ ↦ permFlag_smul_eq_iff K w

/-- The diagonal torus $H \le \mathrm{GL}_n(K)$ lies in $B \cap w B w^{-1}$. -/
theorem diagonalTorus_le_borelInterConjBorel (w : Equiv.Perm (Fin n)) :
    TauCeti.diagonalTorus K n ≤ borelInterConjBorel K w := fun _ hg ↦
  (mem_borelInterConjBorel_iff K w).2 ⟨TauCeti.UpperTriangularGroup.diagonalTorus_le hg,
    fun _ _ hcr ↦ (TauCeti.mem_diagonalTorus_iff.1 hg) (fun h ↦ by subst h; exact lt_irrefl _ hcr)⟩
end BorelInterConjBorel

/-! ### Magyar's theorem (Theorem 3.8) -/

section MagyarTheorem
variable (K : Type*) [Field K] {n : ℕ}

private noncomputable def magyarDownClosure (w : Equiv.Perm (Fin n)) (y : Fin n → K) :
    Finset (Fin n) :=
  let _ := Classical.decEq K
  Finset.univ.filter fun r ↦ ∃ c : Fin n, r ≤ c ∧ w⁻¹ r ≤ w⁻¹ c ∧ y c ≠ 0

private noncomputable def magyarMaxAntichain (w : Equiv.Perm (Fin n)) (y : Fin n → K) :
    Finset (Fin n) :=
  let _ := Classical.decEq K
  Finset.univ.filter fun r ↦ y r ≠ 0 ∧ ∀ c : Fin n, r < c → w⁻¹ r < w⁻¹ c → y c = 0

private lemma magyarDownClosure_smul_subset {w : Equiv.Perm (Fin n)} {g : GL (Fin n) K}
    (hg : g ∈ borelInterConjBorel K w) (y : Fin n → K) :
    magyarDownClosure K w (g • y) ⊆ magyarDownClosure K w y := by
  classical
  rw [mem_borelInterConjBorel_iff] at hg; intro r hr
  simp only [magyarDownClosure, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  obtain ⟨m, hrm, hwrm, hgym⟩ := hr
  obtain ⟨c, -, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ c : Fin n, (g : Matrix (Fin n) (Fin n) K) m c * y c ≠ 0 by
      simpa [Units.smul_def, Matrix.mulVec, dotProduct] using hgym)
  have hmc : m ≤ c := by
    by_contra h
    exact left_ne_zero_of_mul hterm (TauCeti.UpperTriangularGroup.mem_iff.1 hg.1 (lt_of_not_ge h))
  have hwmc : w⁻¹ m ≤ w⁻¹ c := by
    by_contra h; exact left_ne_zero_of_mul hterm (hg.2 m c (lt_of_not_ge h))
  exact ⟨c, le_trans hrm hmc, le_trans hwrm hwmc, right_ne_zero_of_mul hterm⟩

private lemma magyarMaxAntichain_smul {w : Equiv.Perm (Fin n)} {g : GL (Fin n) K}
    (hg : g ∈ borelInterConjBorel K w) (y : Fin n → K) :
    magyarMaxAntichain K w (g • y) = magyarMaxAntichain K w y := by
  classical
  have hiff (z : Fin n → K) (r : Fin n) : r ∈ magyarMaxAntichain K w z ↔
      r ∈ magyarDownClosure K w z ∧
        ∀ c ∈ magyarDownClosure K w z, r ≤ c → w⁻¹ r ≤ w⁻¹ c → c = r := by
    simp only [magyarMaxAntichain, magyarDownClosure, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hzr, hmax⟩ ↦ ⟨⟨r, le_rfl, le_rfl, hzr⟩, fun c ⟨d, hcd, hwcd, hzd⟩ hrc hwrc ↦ ?_⟩,
      fun ⟨⟨c, hrc, hwrc, hzc⟩, hmax⟩ ↦ ⟨(hmax c ⟨c, le_rfl, le_rfl, hzc⟩ hrc hwrc) ▸ hzc,
        fun d hrd hwrd ↦ by by_contra hzd; exact hrd.ne' (hmax d ⟨d, le_rfl, le_rfl, hzd⟩
          hrd.le hwrd.le)⟩⟩
    have heq : r = d := by
      by_contra hne
      exact hzd (hmax d (lt_of_le_of_ne (le_trans hrc hcd) hne)
        (lt_of_le_of_ne (le_trans hwrc hwcd) fun h ↦ hne (w⁻¹.injective h)))
    exact le_antisymm (heq ▸ hcd) hrc
  have hcl : magyarDownClosure K w (g • y) = magyarDownClosure K w y :=
    Finset.Subset.antisymm (magyarDownClosure_smul_subset K hg y)
      (by simpa using magyarDownClosure_smul_subset K (inv_mem hg) (g • y))
  ext r; rw [hiff, hiff, hcl]

private lemma magyarMaxAntichain_sumStdBasis {w : Equiv.Perm (Fin n)} {Δ : Finset (Fin n)}
    (hanti : StrictAntiOn (⇑w⁻¹) (Δ : Set (Fin n))) :
    magyarMaxAntichain K w (sumStdBasis K Δ) = Δ := by
  classical
  ext r; simp only [magyarMaxAntichain, Finset.mem_filter, Finset.mem_univ, true_and,
    sumStdBasis_apply]
  refine ⟨fun ⟨hr, _⟩ ↦ by by_contra h; simp [h] at hr,
    fun hr ↦ ⟨by simp [hr], fun c hrc hwrc ↦ ?_⟩⟩
  by_cases hc : c ∈ Δ
  · exact (lt_asymm hwrc (hanti hr hc hrc)).elim
  · simp [hc]

private lemma exists_mem_magyarMaxAntichain_ge (w : Equiv.Perm (Fin n)) {y : Fin n → K} :
    ∀ (k : ℕ) (r : Fin n), n - r.val ≤ k → y r ≠ 0 →
      ∃ c ∈ magyarMaxAntichain K w y, r ≤ c ∧ w⁻¹ r ≤ w⁻¹ c := by
  classical
  intro k; induction k with
  | zero => intro r hr; omega
  | succ k ih =>
    intro r hr hyr
    by_cases hmax : ∀ c : Fin n, r < c → w⁻¹ r < w⁻¹ c → y c = 0
    · exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, hyr, hmax⟩, le_rfl, le_rfl⟩
    · push Not at hmax; obtain ⟨m, hrm, hwrm, hym⟩ := hmax
      obtain ⟨c, hcΔ, hmc, hwmc⟩ := ih m (by have : r.val < m.val := hrm; omega) hym
      exact ⟨c, hcΔ, le_trans hrm.le hmc, le_trans hwrm.le hwmc⟩

private lemma exists_borelInterConjBorel_smul_sumStdBasis (w : Equiv.Perm (Fin n))
    {y : Fin n → K} (hy : y ≠ 0) :
    ∃ (p : DecoratedPerm n) (g : borelInterConjBorel K w),
      p.perm = w ∧ (g : GL (Fin n) K) • sumStdBasis K p.subset = y := by
  classical
  let Δ : Finset (Fin n) := magyarMaxAntichain K w y
  have hΔne : Δ.Nonempty := by
    obtain ⟨r, hyr⟩ := Function.ne_iff.1 hy
    obtain ⟨c, hcΔ, -, -⟩ := exists_mem_magyarMaxAntichain_ge K w n r (by omega) hyr
    exact ⟨c, hcΔ⟩
  have hanti : StrictAntiOn (⇑w⁻¹) (Δ : Set (Fin n)) := fun r hr c hc hrc ↦ by
    simp only [Δ, Finset.mem_coe, magyarMaxAntichain, Finset.mem_filter, Finset.mem_univ,
      true_and] at hr hc
    by_contra hnot
    exact hc.1 (hr.2 c hrc (lt_of_le_of_ne (le_of_not_gt hnot) fun h ↦ hrc.ne (w⁻¹.injective h)))
  have hdom : ∀ r : Fin n, r ∉ Δ → y r ≠ 0 → ∃ c ∈ Δ, r < c ∧ w⁻¹ r < w⁻¹ c := fun r hrΔ hyr ↦ by
    obtain ⟨c, hcΔ, hrc, hwrc⟩ := exists_mem_magyarMaxAntichain_ge K w n r (by omega) hyr
    have hne : r ≠ c := fun h ↦ hrΔ (h ▸ hcΔ)
    exact ⟨c, hcΔ, lt_of_le_of_ne hrc hne, lt_of_le_of_ne hwrc fun h ↦ hne (w⁻¹.injective h)⟩
  let tgt : Fin n → Fin n := fun r ↦
    if h : r ∉ Δ ∧ y r ≠ 0 then Classical.choose (hdom r h.1 h.2) else r
  have htgt : ∀ r : Fin n, (hr : r ∉ Δ ∧ y r ≠ 0) →
      tgt r ∈ Δ ∧ r < tgt r ∧ w⁻¹ r < w⁻¹ (tgt r) := fun r hr ↦ by
    simpa [tgt, hr] using Classical.choose_spec (hdom r hr.1 hr.2)
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun r c ↦
    if r = c then (if r ∈ Δ then y r else 1)
    else if r ∉ Δ ∧ y r ≠ 0 ∧ c = tgt r then y r else 0
  have hM_up : M.IsUpperTriangular := fun r c hcr ↦ by
    have hne : r ≠ c := hcr.ne'; simp only [M, Matrix.of_apply, hne, ↓reduceIte]
    split_ifs with h2
    · exact (lt_asymm hcr (h2.2.2 ▸ (htgt r ⟨h2.1, h2.2.1⟩).2.1)).elim
    · rfl
  have hM_w : ∀ r c : Fin n, w⁻¹ c < w⁻¹ r → M r c = 0 := fun r c hwcr ↦ by
    have hne : r ≠ c := fun h ↦ by subst h; exact lt_irrefl _ hwcr
    simp only [M, Matrix.of_apply, hne, ↓reduceIte]
    split_ifs with h2
    · exact (lt_asymm hwcr (h2.2.2 ▸ (htgt r ⟨h2.1, h2.2.1⟩).2.2)).elim
    · rfl
  have hM_det : M.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hM_up]
    refine Finset.prod_ne_zero_iff.2 fun r _ ↦ ?_
    simp only [M, Matrix.of_apply, ↓reduceIte]
    split_ifs with hrΔ
    · exact (Finset.mem_filter.1 hrΔ).2.1
    · exact one_ne_zero
  refine ⟨DecoratedPerm.mk w Δ hΔne hanti,
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hM_det,
      (mem_borelInterConjBorel_iff K w).2 ⟨TauCeti.UpperTriangularGroup.mem_iff.2 hM_up, hM_w⟩⟩,
    rfl, ?_⟩
  ext r; change (M *ᵥ sumStdBasis K Δ) r = y r; rw [Matrix.mulVec, dotProduct]
  by_cases hrΔ : r ∈ Δ
  · rw [Finset.sum_eq_single r (fun c _ hcr ↦ by simp [M, hcr.symm, hrΔ])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [M, hrΔ]
  · by_cases hyr : y r = 0
    · rw [hyr]; refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hrc : r = c
      · subst hrc; simp [sumStdBasis_apply, hrΔ]
      · simp [M, hrc, hyr]
    · have htr := htgt r ⟨hrΔ, hyr⟩
      rw [Finset.sum_eq_single (tgt r) (fun c _ hct ↦ by
          by_cases hrc : r = c
          · subst hrc; simp [sumStdBasis_apply, hrΔ]
          · simp [M, hrc, hct]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [M, htr.2.1.ne, hrΔ, hyr, htr.1]

/-- Injectivity of Magyar's orbit map `(w, Δ) ↦ B · (w · ℰ, [v_Δ])` (Theorem 3.8). -/
theorem magyarBorelOrbQuot_injective : Function.Injective (magyarBorelOrbQuot K (n := n)) := by
  rintro ⟨⟨w₁, Δ₁⟩, hΔ₁, hanti₁⟩ ⟨⟨w₂, Δ₂⟩, hΔ₂, hanti₂⟩ heq
  obtain ⟨b, hb⟩ := Quotient.exact' heq
  have hflag : (b : GL (Fin n) K) • (TauCeti.permutationGL (k := K) w₂ • stdCompleteFlag K n) =
      TauCeti.permutationGL (k := K) w₁ • stdCompleteFlag K n := congrArg Prod.fst hb
  have hline : (b : GL (Fin n) K) • decoratedLine K hΔ₂ = decoratedLine K hΔ₁ :=
    congrArg Prod.snd hb
  have hw : w₁ = w₂ := by
    by_contra hne
    have h1 : TauCeti.permutationGL (k := K) w₁ • stdCompleteFlag K n ∈ bruhatCell K w₁ := by
      rw [bruhatCell_eq_borel_orbit]; exact MulAction.mem_orbit_self _
    have h2 : TauCeti.permutationGL (k := K) w₁ • stdCompleteFlag K n ∈ bruhatCell K w₂ := by
      rw [bruhatCell_eq_borel_orbit, ← hflag]; exact ⟨b, rfl⟩
    exact Set.disjoint_left.1 (disjoint_bruhatCell_iff.2 hne) h1 h2
  subst hw
  have hbStab : (b : GL (Fin n) K) ∈ borelInterConjBorel K w₁ :=
    ⟨b.2, MulAction.mem_stabilizer_iff.2 hflag⟩
  have hmk : (b : GL (Fin n) K) • decoratedLine K hΔ₂ =
      Projectivization.mk K ((b : GL (Fin n) K) • sumStdBasis K Δ₂)
        ((smul_ne_zero_iff_ne (b : GL (Fin n) K)).2 (sumStdBasis_ne_zero K hΔ₂)) := rfl
  rw [hmk, decoratedLine_def, Projectivization.mk_eq_mk_iff] at hline
  obtain ⟨c, hc⟩ := hline
  have hunit : magyarMaxAntichain K w₁ (c • sumStdBasis K Δ₁) =
      magyarMaxAntichain K w₁ (sumStdBasis K Δ₁) := by
    classical
    ext r; simp only [magyarMaxAntichain, Finset.mem_filter, Finset.mem_univ, true_and,
      Units.smul_def, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, c.ne_zero, false_or]
  refine DecoratedPerm.ext rfl ?_
  calc
    Δ₁ = magyarMaxAntichain K w₁ (sumStdBasis K Δ₁) :=
      (magyarMaxAntichain_sumStdBasis K hanti₁).symm
    _ = magyarMaxAntichain K w₁ (c • sumStdBasis K Δ₁) := hunit.symm
    _ = magyarMaxAntichain K w₁ ((b : GL (Fin n) K) • sumStdBasis K Δ₂) := by rw [hc]
    _ = magyarMaxAntichain K w₁ (sumStdBasis K Δ₂) := magyarMaxAntichain_smul K hbStab _
    _ = Δ₂ := magyarMaxAntichain_sumStdBasis K hanti₂

/-- Surjectivity of Magyar's orbit map `(w, Δ) ↦ B · (w · ℰ, [v_Δ])` (Theorem 3.8). -/
theorem magyarBorelOrbQuot_surjective : Function.Surjective (magyarBorelOrbQuot K (n := n)) := by
  intro q; induction q using Quotient.inductionOn' with | h pair =>
  rcases pair with ⟨F, L⟩
  obtain ⟨w, hwF⟩ := Set.mem_iUnion.1 (show F ∈ ⋃ w, bruhatCell K w by
    rw [iUnion_bruhatCell_eq_univ]; trivial)
  rw [bruhatCell_eq_borel_orbit] at hwF
  obtain ⟨b, hbF⟩ := MulAction.mem_orbit_iff.1 hwF
  have hmk : ∃ (y : Fin n → K) (hy : y ≠ 0),
      (b⁻¹ : TauCeti.upperTriangularGroup (Fin n) K) • L = Projectivization.mk K y hy := by
    induction ((b⁻¹ : TauCeti.upperTriangularGroup (Fin n) K) • L) using Projectivization.ind
      with | h y hy => exact ⟨y, hy, rfl⟩
  obtain ⟨y, hy, hLy⟩ := hmk
  obtain ⟨p, g, hpw, hgy⟩ := exists_borelInterConjBorel_smul_sumStdBasis K w hy
  let b' : TauCeti.upperTriangularGroup (Fin n) K := b * ⟨g.1, g.2.1⟩
  have hact : b' • (TauCeti.permutationGL (k := K) p.perm • stdCompleteFlag K n,
      decoratedLine K p.nonempty) = (F, L) := by
    refine Prod.ext ?_ ?_
    · change ((b : GL (Fin n) K) * (g : GL (Fin n) K)) •
          (TauCeti.permutationGL (k := K) p.perm • stdCompleteFlag K n) = F
      rw [hpw, mul_smul, MulAction.mem_stabilizer_iff.1 g.2.2]; exact hbF
    · change (b * ⟨g.1, g.2.1⟩ : TauCeti.upperTriangularGroup (Fin n) K) •
          decoratedLine K p.nonempty = L
      rw [mul_smul]
      have hgline : (⟨g.1, g.2.1⟩ : TauCeti.upperTriangularGroup (Fin n) K) •
          decoratedLine K p.nonempty = Projectivization.mk K y hy := by
        have hmk' : (⟨g.1, g.2.1⟩ : TauCeti.upperTriangularGroup (Fin n) K) •
            decoratedLine K p.nonempty =
            Projectivization.mk K ((g : GL (Fin n) K) • sumStdBasis K p.subset)
              ((smul_ne_zero_iff_ne (g : GL (Fin n) K)).2 (sumStdBasis_ne_zero K p.nonempty)) :=
          rfl
        rw [hmk', Projectivization.mk_eq_mk_iff]; exact ⟨1, by simp [hgy]⟩
      rw [hgline, ← hLy, smul_inv_smul]
  exact ⟨p, (Quotient.sound' (⟨b', hact⟩ :
    MulAction.orbitRel (TauCeti.upperTriangularGroup (Fin n) K) _ _ _)).symm⟩

/-- Theorem 3.8: Magyar's bijection between $\widehat{\Sigma}_n$ and
$B \backslash (\mathrm{Fl}_n(K^n) \times \mathbb{P}(K^n))$. -/
noncomputable def magyarEquivBorelFlagProjOrb :
    DecoratedPerm n ≃
      MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K)
        (CompleteFlag K n (Fin n → K) × Projectivization K (Fin n → K)) :=
  Equiv.ofBijective (magyarBorelOrbQuot K)
    ⟨magyarBorelOrbQuot_injective K, magyarBorelOrbQuot_surjective K⟩

/-- Evaluation of `magyarEquivBorelFlagProjOrb` on a decorated permutation. -/
@[simp, grind =]
theorem magyarEquivBorelFlagProjOrb_apply (p : DecoratedPerm n) :
    magyarEquivBorelFlagProjOrb K p = magyarBorelOrbQuot K p := by rfl

/-- Theorem 3.8 (orbit-set form): every $B$-orbit on
$\mathrm{Fl}_n(K^n) \times \mathbb{P}(K^n)$ equals $\mathcal{O}_{(w,\Delta)}$ for a unique
decorated permutation $(w, \Delta)$. -/
theorem existsUnique_decoratedPerm_borelFlagProjOrb
    (F : CompleteFlag K n (Fin n → K)) (L : Projectivization K (Fin n → K)) :
    ∃! p : DecoratedPerm n,
      MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) (F, L) = magyarBorelOrb K p := by
  obtain ⟨p, hp, huniq⟩ :=
    (magyarEquivBorelFlagProjOrb K).bijective.existsUnique (Quotient.mk'' (F, L))
  refine ⟨p, ?_, fun q hq ↦ huniq q ?_⟩
  · dsimp only; rw [magyarBorelOrb_def, MulAction.orbit_eq_iff, MulAction.mem_orbit_iff]
    exact Quotient.exact' hp.symm
  · dsimp only at hq ⊢
    rw [magyarBorelOrb_def, MulAction.orbit_eq_iff, MulAction.mem_orbit_iff] at hq
    exact (Quotient.sound' hq).symm
end MagyarTheorem

/-! ### $i$-decorated permutations and $S_i$-orbits (Notation 3.9) -/

section DecoratedPermAt

/-- Notation 3.9: the set $\widehat{\Sigma}_n(i)$ of $i$-decorated permutations
$(w, \Delta)$ with $\max(\Delta) = i$. -/
abbrev DecoratedPermAt (n : ℕ) (i : Fin n) : Type :=
  {p : DecoratedPerm n // p.1.2.max' p.2.1 = i}

variable (K : Type*) [Field K] {n : ℕ}

/-- Notation 3.9: $[v_\Delta] \in \mathcal{O}_i \iff \max(\Delta) = i$. -/
theorem mem_borelLineOrb_decoratedLine_iff (i : Fin n) {Δ : Finset (Fin n)} (hΔ : Δ.Nonempty) :
    decoratedLine K hΔ ∈ borelLineOrb K i ↔ Δ.max' hΔ = i := by
  rw [decoratedLine_def, mem_borelLineOrb_iff, Finset.max'_eq_iff]
  simp only [sumStdBasis_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not]
  exact and_congr_right fun _ ↦ ⟨fun h j hj ↦ le_of_not_gt fun hlt ↦ h j hlt hj,
    fun h j hij hj ↦ not_lt_of_ge (h j hj) hij⟩

/-- Explicit upper-unitriangular matrix $b \in B$ from Theorem 3.5 sending
$e_i \mapsto e_i - \sum_{j \in \Delta \setminus \{i\}} e_j$ and fixing $e_m$ ($m \ne i$). -/
noncomputable def lineToStdBasisGL (i : Fin n) (Δ : Finset (Fin n)) (hΔ : Δ.Nonempty)
    (hmax : Δ.max' hΔ = i) : TauCeti.upperTriangularGroup (Fin n) K :=
  let M : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun r c ↦ if r = c then 1 else if c = i ∧ r ∈ Δ then -1 else 0
  have hup : M.IsUpperTriangular := fun r c hcr ↦ by
    have hne : r ≠ c := hcr.ne'; simp only [M, Matrix.of_apply, hne, ↓reduceIte]
    split_ifs with h2
    · exact (not_lt_of_ge (h2.1 ▸ hmax ▸ Finset.le_max' Δ r h2.2) hcr).elim
    · rfl
  have hdet : M.det ≠ 0 := by rw [Matrix.det_of_isUpperTriangular hup]; simp [M]
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, TauCeti.UpperTriangularGroup.mem_iff.2 hup⟩

/-- Matrix entries of `lineToStdBasisGL`. -/
@[simp, grind =]
theorem lineToStdBasisGL_apply (i : Fin n) (Δ : Finset (Fin n)) (hΔ : Δ.Nonempty)
    (hmax : Δ.max' hΔ = i) (r c : Fin n) :
    ((lineToStdBasisGL K i Δ hΔ hmax : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r c =
      if r = c then 1 else if c = i ∧ r ∈ Δ then -1 else 0 := by rfl

/-- Action of `lineToStdBasisGL` on $e_i$:
$b \cdot e_i = e_i - \sum_{j \in \Delta \setminus \{i\}} e_j$. -/
theorem lineToStdBasisGL_mulVec_single_self (i : Fin n) (Δ : Finset (Fin n)) (hΔ : Δ.Nonempty)
    (hmax : Δ.max' hΔ = i) :
    ((lineToStdBasisGL K i Δ hΔ hmax : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
        (Pi.single i (1 : K) : Fin n → K) =
      Pi.single i (1 : K) - ∑ j ∈ Δ.erase i, Pi.single j (1 : K) := by
  ext r; rw [Matrix.mulVec_single_one, Matrix.col_apply, lineToStdBasisGL_apply, Pi.sub_apply,
    Finset.sum_apply]
  by_cases hri : r = i
  · subst hri
    have hsum : ∑ j ∈ Δ.erase r, (Pi.single j (1 : K) : Fin n → K) r = 0 :=
      Finset.sum_eq_zero fun j hj ↦ Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj).symm _
    simp [hsum]
  · by_cases hrΔ : r ∈ Δ
    · have hsum : ∑ j ∈ Δ.erase i, (Pi.single j (1 : K) : Fin n → K) r = 1 := by
        rw [Finset.sum_eq_single r (fun j _ hjr ↦ Pi.single_eq_of_ne hjr.symm _)
          (fun h ↦ (h (Finset.mem_erase.2 ⟨hri, hrΔ⟩)).elim), Pi.single_eq_same]
      simp [hri, hrΔ, hsum]
    · have hsum : ∑ j ∈ Δ.erase i, (Pi.single j (1 : K) : Fin n → K) r = 0 :=
        Finset.sum_eq_zero fun j hj ↦
          Pi.single_eq_of_ne (fun h ↦ hrΔ (by subst h; exact Finset.mem_of_mem_erase hj)) _
      simp [hri, hrΔ, hsum]

/-- Action of `lineToStdBasisGL` on $e_m$ for $m \ne i$: $b \cdot e_m = e_m$. -/
theorem lineToStdBasisGL_mulVec_single_ne (i : Fin n) (Δ : Finset (Fin n)) (hΔ : Δ.Nonempty)
    (hmax : Δ.max' hΔ = i) {m : Fin n} (hmi : m ≠ i) :
    ((lineToStdBasisGL K i Δ hΔ hmax : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
        (Pi.single m (1 : K) : Fin n → K) = Pi.single m (1 : K) := by
  ext r; rw [Matrix.mulVec_single_one, Matrix.col_apply, lineToStdBasisGL_apply]
  by_cases hrm : r = m
  · subst hrm; simp
  · simp [hrm, hmi]

/-- `lineToStdBasisGL` carries $v_\Delta$ onto $e_i$. -/
theorem lineToStdBasisGL_smul_sumStdBasis (i : Fin n) (Δ : Finset (Fin n)) (hΔ : Δ.Nonempty)
    (hmax : Δ.max' hΔ = i) :
    (lineToStdBasisGL K i Δ hΔ hmax : GL (Fin n) K) • sumStdBasis K Δ = Pi.single i (1 : K) := by
  have hiΔ : i ∈ Δ := hmax ▸ Finset.max'_mem Δ hΔ
  change ((lineToStdBasisGL K i Δ hΔ hmax : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).mulVecLin
    (sumStdBasis K Δ) = Pi.single i (1 : K)
  rw [sumStdBasis_eq_sum, map_sum, ← Finset.add_sum_erase _ _ hiΔ]
  simp_rw [Matrix.mulVecLin_apply]
  rw [lineToStdBasisGL_mulVec_single_self,
    Finset.sum_congr rfl fun j hj ↦
      lineToStdBasisGL_mulVec_single_ne K i Δ hΔ hmax (Finset.ne_of_mem_erase hj), sub_add_cancel]

/-- `lineToStdBasisGL` carries $[v_\Delta]$ onto $[e_i]$. -/
theorem lineToStdBasisGL_smul_decoratedLine (i : Fin n) (Δ : Finset (Fin n)) (hΔ : Δ.Nonempty)
    (hmax : Δ.max' hΔ = i) :
    (lineToStdBasisGL K i Δ hΔ hmax : GL (Fin n) K) • decoratedLine K hΔ = stdLine K i := by
  have hmk : (lineToStdBasisGL K i Δ hΔ hmax : GL (Fin n) K) • decoratedLine K hΔ =
      Projectivization.mk K ((lineToStdBasisGL K i Δ hΔ hmax : GL (Fin n) K) • sumStdBasis K Δ)
        ((smul_ne_zero_iff_ne _).2 (sumStdBasis_ne_zero K hΔ)) := rfl
  rw [hmk, stdLine_def, Projectivization.mk_eq_mk_iff]
  exact ⟨1, by simp [lineToStdBasisGL_smul_sumStdBasis K i Δ hΔ hmax]⟩

private noncomputable def decoratedPermEquivSigmaStabOrb :
    DecoratedPerm n ≃
      Σ i : Fin n,
        MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K)) :=
  (magyarEquivBorelFlagProjOrb K).trans
    ((borelFlagProjOrbitEquivSigma K).trans
      (Equiv.sigmaCongrRight (borelFlagLineOrbEquivStabOrbit K)))

private lemma decoratedPermEquivSigmaStabOrb_apply (p : DecoratedPerm n) (i : Fin n)
    (hmax : p.1.2.max' p.2.1 = i) :
    decoratedPermEquivSigmaStabOrb K p =
      ⟨i, Quotient.mk'' ((lineToStdBasisGL K i p.1.2 p.2.1 hmax : GL (Fin n) K) •
        TauCeti.permutationGL (k := K) p.1.1 • stdCompleteFlag K n)⟩ := by
  let L : borelLineOrb K i :=
    ⟨decoratedLine K p.nonempty, (mem_borelLineOrb_decoratedLine_iff K i p.nonempty).2 hmax⟩
  let b := lineToStdBasisGL K i p.1.2 p.2.1 hmax
  have hq : (Quotient.mk''
      ((b : GL (Fin n) K) • TauCeti.permutationGL (k := K) p.1.1 • stdCompleteFlag K n,
        (⟨stdLine K i, stdLine_mem_borelLineOrb K i⟩ : borelLineOrb K i)) :
      MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K)
        (CompleteFlag K n (Fin n → K) × borelLineOrb K i)) =
      Quotient.mk'' (TauCeti.permutationGL (k := K) p.1.1 • stdCompleteFlag K n, L) := by
    refine Quotient.sound' (⟨b, ?_⟩ :
      MulAction.orbitRel (TauCeti.upperTriangularGroup (Fin n) K) _ _ _)
    refine Prod.ext rfl (Subtype.ext ?_)
    exact lineToStdBasisGL_smul_decoratedLine K i p.1.2 p.2.1 hmax
  change Equiv.sigmaCongrRight (borelFlagLineOrbEquivStabOrbit K)
      (borelFlagProjOrbitEquivSigma K
        (Quotient.mk'' (TauCeti.permutationGL (k := K) p.1.1 • stdCompleteFlag K n, L.1))) = _
  rw [borelFlagProjOrbitEquivSigma_mk, Equiv.sigmaCongrRight_apply, ← hq,
    borelFlagLineOrbEquivStabOrbit_mk_stdLine]

/-- Equation (3.4): bijection between $\widehat{\Sigma}_n(i)$ and
$S_i \backslash \mathrm{Fl}_n(K^n)$, sending $(w, \Delta) \mapsto S_i b \cdot (w \cdot \mathcal{E})$
for $b = \mathrm{lineToStdBasisGL}$. -/
noncomputable def magyarStabOrbQuot (i : Fin n) :
    DecoratedPermAt n i ≃
      MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K)) :=
  Equiv.ofBijective
    (fun p ↦ Quotient.mk''
      ((lineToStdBasisGL K i p.1.1.2 p.1.2.1 p.2 : GL (Fin n) K) •
        TauCeti.permutationGL (k := K) p.1.1.1 • stdCompleteFlag K n))
    ⟨fun p₁ p₂ heq ↦ by
        dsimp only at heq
        have hσ : decoratedPermEquivSigmaStabOrb K p₁.1 = decoratedPermEquivSigmaStabOrb K p₂.1 :=
          by rw [decoratedPermEquivSigmaStabOrb_apply K p₁.1 i p₁.2,
              decoratedPermEquivSigmaStabOrb_apply K p₂.1 i p₂.2, heq]
        exact Subtype.ext ((decoratedPermEquivSigmaStabOrb K).injective hσ),
     fun q ↦ by
        let p : DecoratedPerm n := (decoratedPermEquivSigmaStabOrb K).symm ⟨i, q⟩
        have hp : decoratedPermEquivSigmaStabOrb K p = ⟨i, q⟩ :=
          (decoratedPermEquivSigmaStabOrb K).apply_symm_apply ⟨i, q⟩
        have hmax : p.1.2.max' p.2.1 = i := congrArg Sigma.fst
          ((decoratedPermEquivSigmaStabOrb_apply K p (p.1.2.max' p.2.1) rfl).symm.trans hp)
        exact ⟨⟨p, hmax⟩, eq_of_heq
          (Sigma.mk.inj ((decoratedPermEquivSigmaStabOrb_apply K p i hmax).symm.trans hp)).2⟩⟩

/-- Explicit evaluation formula for `magyarStabOrbQuot` (Equation (3.4)). -/
@[simp, grind =]
theorem magyarStabOrbQuot_apply (i : Fin n) (p : DecoratedPermAt n i) :
    magyarStabOrbQuot K i p = Quotient.mk''
      ((lineToStdBasisGL K i p.1.1.2 p.1.2.1 p.2 : GL (Fin n) K) •
        TauCeti.permutationGL (k := K) p.1.1.1 • stdCompleteFlag K n) := by rfl

/-- Compatibility of `magyarStabOrbQuot` with `borelFlagLineOrbEquivStabOrbit`. -/
theorem borelFlagLineOrbEquivStabOrbit_symm_magyarStabOrbQuot (i : Fin n)
    (p : DecoratedPermAt n i) :
    (borelFlagLineOrbEquivStabOrbit K i).symm (magyarStabOrbQuot K i p) =
      Quotient.mk'' (TauCeti.permutationGL (k := K) p.1.perm • stdCompleteFlag K n,
        (⟨decoratedLine K p.1.nonempty,
          (mem_borelLineOrb_decoratedLine_iff K i p.1.nonempty).2 p.2⟩ : borelLineOrb K i)) := by
  rw [magyarStabOrbQuot_apply, borelFlagLineOrbEquivStabOrbit_symm_mk]
  refine Quotient.sound' (⟨lineToStdBasisGL K i p.1.1.2 p.1.2.1 p.2, ?_⟩ :
    MulAction.orbitRel (TauCeti.upperTriangularGroup (Fin n) K) _ _ _)
  refine Prod.ext rfl (Subtype.ext ?_)
  exact lineToStdBasisGL_smul_decoratedLine K i p.1.1.2 p.1.2.1 p.2

/-- Compatibility of `magyarStabOrbQuot` with `borelFlagProjOrbitEquivSigma`. -/
theorem borelFlagProjOrbitEquivSigma_magyarBorelOrbQuot (i : Fin n) (p : DecoratedPermAt n i) :
    borelFlagProjOrbitEquivSigma K (magyarBorelOrbQuot K p.1) =
      ⟨i, (borelFlagLineOrbEquivStabOrbit K i).symm (magyarStabOrbQuot K i p)⟩ := by
  rw [borelFlagLineOrbEquivStabOrbit_symm_magyarStabOrbQuot, magyarBorelOrbQuot_def]
  exact borelFlagProjOrbitEquivSigma_mk K i
    (TauCeti.permutationGL (k := K) p.1.perm • stdCompleteFlag K n)
    ⟨decoratedLine K p.1.nonempty, (mem_borelLineOrb_decoratedLine_iff K i p.1.nonempty).2 p.2⟩

/-- Any $b \in B$ with $b \cdot [v_\Delta] = [e_i]$ represents `magyarStabOrbQuot K i p`. -/
theorem magyarStabOrbQuot_eq_mk_of_smul_decoratedLine (i : Fin n) (p : DecoratedPermAt n i)
    {b : TauCeti.upperTriangularGroup (Fin n) K}
    (hb : (b : GL (Fin n) K) • decoratedLine K p.1.nonempty = stdLine K i) :
    magyarStabOrbQuot K i p = Quotient.mk''
      ((b : GL (Fin n) K) • TauCeti.permutationGL (k := K) p.1.perm • stdCompleteFlag K n) := by
  let b₀ := lineToStdBasisGL K i p.1.1.2 p.1.2.1 p.2
  have hs : (b₀ : GL (Fin n) K) * (b : GL (Fin n) K)⁻¹ ∈ borelLineStab K i := by
    rw [borelLineStab_def, Subgroup.mem_inf]
    refine ⟨mul_mem b₀.2 (inv_mem b.2), MulAction.mem_stabilizer_iff.2 ?_⟩
    rw [mul_smul]; conv_lhs => rw [← hb]
    rw [inv_smul_smul, lineToStdBasisGL_smul_decoratedLine K i p.1.1.2 p.1.2.1 p.2]
  rw [magyarStabOrbQuot_apply]
  refine Quotient.sound' (⟨⟨(b₀ : GL (Fin n) K) * (b : GL (Fin n) K)⁻¹, hs⟩, ?_⟩ :
    MulAction.orbitRel (borelLineStab K i) _ _ _)
  change ((b₀ : GL (Fin n) K) * (b : GL (Fin n) K)⁻¹) •
      ((b : GL (Fin n) K) • TauCeti.permutationGL (k := K) p.1.perm • stdCompleteFlag K n) =
    (b₀ : GL (Fin n) K) • TauCeti.permutationGL (k := K) p.1.perm • stdCompleteFlag K n
  rw [mul_smul, inv_smul_smul]
end DecoratedPermAt

/-! ### Bijection with strict partial permutations (Proposition 4.13) -/

section StrictPartialPermBijection

private lemma fin_le_of_strictMono {k : ℕ} (f : Fin k → Fin k) (hf : StrictMono f) (i : Fin k) :
    i ≤ f i := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hi))
      (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))))

private lemma strictMono_fin_eq_id {k : ℕ} (f : Fin k → Fin k) (hf : StrictMono f) : f = id := by
  ext i; refine le_antisymm ?_ (fin_le_of_strictMono f hf i)
  simpa [Fin.le_rev_iff] using fin_le_of_strictMono (fun j : Fin k ↦ Fin.rev (f j.rev))
    (fun _ _ h ↦ Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr h))) i.rev

private lemma strictAnti_fin_eq_rev {k : ℕ} (f : Fin k → Fin k) (hf : StrictAnti f) :
    f = Fin.rev := by
  have hid := strictMono_fin_eq_id (fun i ↦ Fin.rev (f i)) fun _ _ h ↦ Fin.rev_lt_rev.mpr (hf h)
  ext i; simpa using congrArg (fun j : Fin k ↦ (Fin.rev j).1) (congrFun hid i)

private local instance instDecidablePredDecoratedPerm {n : ℕ} :
    DecidablePred (fun p : Equiv.Perm (Fin n) × Finset (Fin n) ↦
      p.2.Nonempty ∧ StrictAntiOn (⇑p.1⁻¹) (p.2 : Set (Fin n))) :=
  fun p ↦ decidable_of_iff (p.2.Nonempty ∧ ∀ x ∈ p.2, ∀ y ∈ p.2, x < y → p.1⁻¹ y < p.1⁻¹ x)
    (and_congr Iff.rfl ⟨fun h _ hx _ hy hlt ↦ h _ hx _ hy hlt,
      fun h _ hx _ hy hlt ↦ h hx hy hlt⟩)

private lemma card_sdiff_dom_eq_ran {n : ℕ} (κ : StrictPartialPerm (Fin n)) :
    #(Finset.univ \ κ.dom) = #(Finset.univ \ κ.ran) := by
  have hcdom : #κ.dom = #κ.ran := by
    rw [← Fintype.card_coe κ.dom, ← Fintype.card_coe κ.ran]; exact Fintype.card_congr κ.toEquiv
  simp [Finset.card_sdiff_of_subset (Finset.subset_univ _), hcdom]

/-- Proposition 4.13: canonical bijection
$\widehat{\Sigma}_n \xrightarrow{\sim} \mathcal{I}_n$. -/
noncomputable def decoratedPermEquivStrictPartialPerm (n : ℕ) :
    DecoratedPerm n ≃ StrictPartialPerm (Fin n) where
  toFun p := StrictPartialPerm.restrictPerm (Fin n) p.1.1 p.2.1
  invFun κ :=
    let M : Finset (Fin n) := Finset.univ \ κ.dom
    let Δ : Finset (Fin n) := Finset.univ \ κ.ran
    have hΔ : Δ.Nonempty := by
      obtain ⟨y, hy⟩ := κ.ran_ne_univ
      exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hy]⟩⟩
    let m : Fin #Δ ≃o M := M.orderIsoOfFin (card_sdiff_dom_eq_ran κ)
    let ℓ : Fin #Δ ≃o Δ := Δ.orderIsoOfFin rfl
    let w : Equiv.Perm (Fin n) :=
      { toFun := fun x ↦ if hx : x ∈ κ.dom then (κ.toEquiv ⟨x, hx⟩).1
          else (ℓ (Fin.rev (m.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩))).1
        invFun := fun y ↦ if hy : y ∈ κ.ran then (κ.toEquiv.symm ⟨y, hy⟩).1
          else (m (Fin.rev (ℓ.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩))).1
        left_inv := fun x ↦ by
          dsimp only; split_ifs with hx hy₁ hy₂
          · simp
          · exact absurd (κ.toEquiv ⟨x, hx⟩).2 hy₁
          · exact absurd hy₂ (Finset.mem_sdiff.mp (ℓ _).2).2
          · simp
        right_inv := fun y ↦ by
          dsimp only; split_ifs with hy hx₁ hx₂
          · simp
          · exact absurd (κ.toEquiv.symm ⟨y, hy⟩).2 hx₁
          · exact absurd hx₂ (Finset.mem_sdiff.mp (m _).2).2
          · simp }
    have hanti : StrictAntiOn (⇑w⁻¹) (Δ : Set (Fin n)) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
      have hy₁' : y₁ ∉ κ.ran := (Finset.mem_sdiff.mp hy₁).2
      have hy₂' : y₂ ∉ κ.ran := (Finset.mem_sdiff.mp hy₂).2
      change w.symm y₂ < w.symm y₁
      simp only [w, Equiv.coe_fn_symm_mk, dite_eq_right (fun h ↦ absurd h hy₁'),
        dite_eq_right (fun h ↦ absurd h hy₂')]
      exact m.strictMono (Fin.rev_lt_rev.mpr (ℓ.symm.strictMono (Subtype.mk_lt_mk.mpr hlt)))
    ⟨(w, Δ), hΔ, hanti⟩
  left_inv p := by
    rcases p with ⟨⟨w, Δ⟩, hΔ, hanti⟩; apply Subtype.ext; apply Prod.ext
    · refine Equiv.Perm.ext fun x ↦ ?_
      set κ := StrictPartialPerm.restrictPerm (Fin n) w hΔ; rw [Equiv.coe_fn_mk]
      split_ifs with hx
      · have hnot : w x ∉ Δ := by simpa [κ] using hx
        have hrhs : κ.toPEquiv x = some (w x) := by
          change (StrictPartialPerm.restrictPerm (Fin n) w hΔ).toPEquiv x = some (w x)
          rw [StrictPartialPerm.restrictPerm_toPEquiv_apply]; simp [hnot]
        exact Option.some.inj ((Option.some_get (StrictPartialPerm.mem_dom_iff.mp hx)).trans hrhs)
      · have hxM : x ∈ Finset.univ \ κ.dom := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
        set M := Finset.univ \ κ.dom; set Δ' := Finset.univ \ κ.ran
        have hmem_of : ∀ y ∈ Δ, y ∈ Δ' := fun y hy ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h ↦ by rw [StrictPartialPerm.ran_restrictPerm, Finset.mem_sdiff] at h; exact h.2 hy⟩
        set m := M.orderIsoOfFin (card_sdiff_dom_eq_ran κ); set ℓ := Δ'.orderIsoOfFin rfl
        have hwΔ : ∀ i, w (m i).1 ∈ Δ := fun i ↦ by
          have hm := (m i).2; rw [Finset.mem_sdiff, StrictPartialPerm.mem_dom_iff,
            StrictPartialPerm.restrictPerm_toPEquiv_apply] at hm; by_contra hnot; simp [hnot] at hm
        have hmemΔ : ∀ i, w (m i).1 ∈ Δ' := fun i ↦ hmem_of _ (hwΔ i)
        let φ : Fin #Δ' → Fin #Δ' := fun i ↦ ℓ.symm ⟨w (m i).1, hmemΔ i⟩
        have hφ_anti : StrictAnti φ := fun i₁ i₂ hlt ↦ by
          by_contra hnot
          have hw_le : w (m i₁).1 ≤ w (m i₂).1 := by
            have hle := ℓ.monotone (le_of_not_gt hnot)
            rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at hle
            exact Subtype.mk_le_mk.mp hle
          rcases lt_or_eq_of_le hw_le with hwlt | hweq
          · have hlt' := hanti (hwΔ i₁) (hwΔ i₂) hwlt
            simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hlt'
            exact lt_asymm (Subtype.mk_lt_mk.mp (m.strictMono hlt)) hlt'
          · exact (ne_of_lt hlt) (m.injective (Subtype.ext (w.injective hweq)))
        have hφ_eq : φ (m.symm ⟨x, hxM⟩) = Fin.rev (m.symm ⟨x, hxM⟩) :=
          congrFun (strictAnti_fin_eq_rev φ hφ_anti) (m.symm ⟨x, hxM⟩)
        have hℓ : (ℓ (φ (m.symm ⟨x, hxM⟩))).1 = (ℓ (Fin.rev (m.symm ⟨x, hxM⟩))).1 :=
          congrArg (fun j ↦ (ℓ j).1) hφ_eq
        have hℓL : (ℓ (φ (m.symm ⟨x, hxM⟩))).1 = w x := by
          simp only [φ, OrderIso.apply_symm_apply]
        exact hℓ.symm.trans hℓL
    · change Finset.univ \ (StrictPartialPerm.restrictPerm (Fin n) w hΔ).ran = Δ
      rw [StrictPartialPerm.ran_restrictPerm, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
  right_inv κ := by
    ext1; apply PEquiv.ext; intro x
    dsimp only [StrictPartialPerm.restrictPerm_toPEquiv_apply, Equiv.coe_fn_mk]
    split_ifs with hx hran hran'
    · exfalso; exact (Finset.mem_sdiff.mp hran).2 (κ.toEquiv ⟨x, hx⟩).2
    · exact Option.some_get (StrictPartialPerm.mem_dom_iff.mp hx)
    · rw [StrictPartialPerm.mem_dom_iff] at hx; cases h : κ.toPEquiv x <;> simp_all
    · exfalso; exact hran' ((Finset.univ \ κ.ran).orderIsoOfFin rfl _).2

/-- Explicit restriction formula (Proposition 4.13):
$\Phi(w, \Delta) = w|_{\{0,\dots,n-1\} \setminus w^{-1}(\Delta)}$. -/
@[simp, grind =]
theorem decoratedPermEquivStrictPartialPerm_apply_toPEquiv {n : ℕ} (p : DecoratedPerm n)
    (x : Fin n) :
    (decoratedPermEquivStrictPartialPerm n p).toPEquiv x =
      if p.perm x ∈ p.subset then none else some (p.perm x) := by rfl

/-- The domain of $\Phi(w, \Delta)$ is `Finset.univ \ Δ.image w⁻¹`. -/
@[simp, grind =]
theorem decoratedPermEquivStrictPartialPerm_dom {n : ℕ} (p : DecoratedPerm n) :
    (decoratedPermEquivStrictPartialPerm n p).dom =
      Finset.univ \ p.subset.image (⇑p.perm⁻¹) := by
  ext x
  simp only [StrictPartialPerm.mem_dom_iff, decoratedPermEquivStrictPartialPerm_apply_toPEquiv,
    Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and]
  have himg : (∃ y ∈ p.subset, p.perm⁻¹ y = x) ↔ p.perm x ∈ p.subset :=
    ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa using hy, fun hx ↦ ⟨p.perm x, hx, by simp⟩⟩
  rw [himg]; split_ifs with h <;> simp [h]

/-- The range of $\Phi(w, \Delta)$ is `Finset.univ \ Δ`. -/
@[simp, grind =]
theorem decoratedPermEquivStrictPartialPerm_ran {n : ℕ} (p : DecoratedPerm n) :
    (decoratedPermEquivStrictPartialPerm n p).ran = Finset.univ \ p.subset :=
  StrictPartialPerm.ran_restrictPerm (Fin n) p.perm p.nonempty

variable (K : Type*) [Field K]

/-- Composite bijection $B \backslash (\mathrm{Fl}_n \times \mathbb{P}^{n-1}) \simeq \mathcal{I}_n$
combining Theorem 3.8 and Proposition 4.13. -/
noncomputable def borelFlagProjOrbEquivStrictPartialPerm (n : ℕ) :
    MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K)
      (CompleteFlag K n (Fin n → K) × Projectivization K (Fin n → K)) ≃
    StrictPartialPerm (Fin n) :=
  (magyarEquivBorelFlagProjOrb K).symm.trans (decoratedPermEquivStrictPartialPerm n)

/-- Evaluation of `borelFlagProjOrbEquivStrictPartialPerm` on a Magyar orbit class. -/
@[simp, grind =]
theorem borelFlagProjOrbEquivStrictPartialPerm_magyarBorelOrbQuot {n : ℕ} (p : DecoratedPerm n) :
    borelFlagProjOrbEquivStrictPartialPerm K n (magyarBorelOrbQuot K p) =
      decoratedPermEquivStrictPartialPerm n p := by
  rw [borelFlagProjOrbEquivStrictPartialPerm, Equiv.trans_apply,
    ← magyarEquivBorelFlagProjOrb_apply, Equiv.symm_apply_apply]

/-- Explicit `Fintype` structure on $B \backslash (\mathrm{Fl}_n(K^n) \times \mathbb{P}(K^n))$
(intentionally non-instance). -/
@[instance_reducible]
noncomputable def fintypeBorelFlagProjOrb (n : ℕ) :
    Fintype (MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K)
      (CompleteFlag K n (Fin n → K) × Projectivization K (Fin n → K))) :=
  Fintype.ofEquiv (DecoratedPerm n) (magyarEquivBorelFlagProjOrb K)

/-- Explicit `Fintype` structure on $S_i \backslash \mathrm{Fl}_n(K^n)$
(intentionally non-instance). -/
@[instance_reducible]
noncomputable def fintypeStabOrb {n : ℕ} (i : Fin n) :
    Fintype (MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) :=
  Fintype.ofEquiv (DecoratedPermAt n i) (magyarStabOrbQuot K i)

/-- The number of $S_i$-orbits on $\mathrm{Fl}_n(K^n)$ equals
`Fintype.card (DecoratedPermAt n i)`. -/
theorem card_stabOrb_eq_card_decoratedPermAt {n : ℕ} (i : Fin n) :
    Nat.card (MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) =
      Fintype.card (DecoratedPermAt n i) := by
  rw [Nat.card_congr (magyarStabOrbQuot K i).symm, Nat.card_eq_fintype_card]

/-- Cardinality corollary of Theorem 3.8 and Proposition 4.13:
$|B \backslash (\mathrm{Fl}_n(K^n) \times \mathbb{P}(K^n))| = |\mathcal{I}_n|$. -/
theorem card_borelFlagProjOrb_eq_card_strictPartialPerm (n : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K)
      (CompleteFlag K n (Fin n → K) × Projectivization K (Fin n → K))) =
      Fintype.card (StrictPartialPerm (Fin n)) := by
  rw [Nat.card_congr (borelFlagProjOrbEquivStrictPartialPerm K n), Nat.card_eq_fintype_card]

/-- Binomial-sum formula $|B \backslash (\mathrm{Fl}_n \times \mathbb{P}^{n-1})| =
\sum_{r=0}^{n-1} \binom{n}{r}^2 r!$. -/
theorem card_borelFlagProjOrb_eq_sum (n : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K)
      (CompleteFlag K n (Fin n → K) × Projectivization K (Fin n → K))) =
      ∑ r ∈ Finset.range n, n.choose r ^ 2 * r.factorial := by
  rw [card_borelFlagProjOrb_eq_card_strictPartialPerm, StrictPartialPerm.card_strictPartialPerm,
    Fintype.card_fin]
end StrictPartialPermBijection

end Papers.arxiv_2502_10912
