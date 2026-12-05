module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez, "A
   Frattini theory for evolution algebras", arXiv:2507.01935, https://arxiv.org/abs/2507.01935v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01935.SupersolvableSeriesProps
public import Papers.arxiv_2507_01935.FrattiniFamilyT

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# The Supersolvable Nilradical of an Evolution Algebra

Formalization of the main theorems of Section 3.2 and the `snil(E) ∩ Asoc(E) = Asoc₁(E)` remark
of Section 4 of Manuel Ladra and Andrés Pérez-Rodríguez, *A Frattini theory for evolution algebras*,
`arXiv:2507.01935v1`. All results are proved under standard Lean axioms.

## Main declarations

- **Nilpotency criterion and sums (`prop:nilp_series`, `prop:sumsnil`)**: `prop_nilp_series`,
  `prop_sumsnil`.
- **Largest `E`-supersolvable nilpotent ideal**: `thm_snil_largest`.
- **The supersolvable nilradical (`snil(E)`)**: `supersolvableNilradical`,
  `supersolvableNilradical_def`, `supersolvableNilradical_eq_supersolvableSeries_of_stabilizes`,
  `isRelativeSupersolvable_supersolvableNilradical`, `isNilpotent_supersolvableNilradical`,
  `le_supersolvableNilradical`, `le_supersolvableNilradical_iff`,
  `supersolvableSeries_le_supersolvableNilradical`, `oneDimAbelianSocle_le_supersolvableNilradical`,
  `isRelativeSupersolvable_upperAnnihilatingIdeal`, `basicNilradical_le_supersolvableNilradical`,
  `supersolvableNilradical_eq_top_of_isAbelian`, `supersolvableNilradical_map`.
- **Comparison with `nil(E)` and abelian socle (`cor:snil_max`)**:
  `snil_eq_nilradical_of_isFamilyT`, `cor_snil_max`,
  `snil_inf_abelianSocle_eq_oneDimAbelianSocle`.

## Source correspondence

- `frattini_evolution.tex`:
  -  (L395–406): `prop_nilp_series`.
  -  (L410–424): `prop_sumsnil`.
  - Theorem (L427–434): `thm_snil_largest`.
  - Definition (L439–441): `supersolvableNilradical`.
  - Remark (L473): `snil_eq_nilradical_of_isFamilyT`.
  -  (L475–481): `cor_snil_max`.
  - Remark (L495): `snil_inf_abelianSocle_eq_oneDimAbelianSocle`.

## Formalization Notes

None in these results.
-/

public section

namespace Papers.arxiv_2507_01935

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. Auxiliary lemmas -/

section Auxiliary

private lemma isNilpotent_of_isRightNilpotent_of_comm {K B : Type*} [Field K]
    [NonUnitalNonAssocRing B] [Module K B] (hcomm : ∀ x y : B, x * y = y * x)
    (h : IsRightNilpotent K B) : NonAssocAlgebra.IsNilpotent K B := by
  let inst : NonUnitalNonAssocCommRing B :=
    { (inferInstance : NonUnitalNonAssocRing B) with mul_comm := hcomm }
  exact (@isRightNilpotent_iff_isNilpotent_of_comm K B _ inst _).mp h

private lemma isNilpotent_of_le {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    {I J : Ideal K A} (hIJ : I ≤ J) (hJ : NonAssocAlgebra.IsNilpotent K J) :
    NonAssocAlgebra.IsNilpotent K I := by
  let f : I →ₙₐ[K] J :=
    { toFun := fun x ↦ ⟨x.1, hIJ x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hmap : ∀ k ≥ 1, (lowerPower K I k).map (Ideal.homToLinearMap f) ≤ lowerPower K J k := by
    intro k hk1
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · omega
      · simp [lowerPower_one]
      · rw [Submodule.map_le_iff_le_comap, lowerPower_eq_iSup K I (by omega)]
        refine iSup₂_le fun i hi ↦ ?_
        simp only [Finset.mem_Ico] at hi
        rw [mulSubmodule_le_iff]
        intro x hx y hy
        change f (x * y) ∈ lowerPower K J (k + 2)
        rw [map_mul, show k + 2 = i + (k + 2 - i) by omega]
        exact mul_mem_lowerPower hi.1 (by omega)
          (ih i hi.2 hi.1 (Submodule.mem_map.mpr ⟨x, hx, rfl⟩))
          (ih (k + 2 - i) (by omega) (by omega) (Submodule.mem_map.mpr ⟨y, hy, rfl⟩))
  obtain ⟨k, hk1, hk⟩ := hJ
  refine ⟨k, hk1, eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot K).mpr ?_⟩
  have hmem : f x ∈ lowerPower K J k := hmap k hk1 (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
  rw [hk, Submodule.mem_bot] at hmem
  exact Subtype.ext (congrArg (fun z : J ↦ (z : A)) hmem)

private lemma supersolvableSeries_le_of_succ_eq {ι K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) {r : ℕ}
    (hstab : supersolvableSeries b (r + 1) = supersolvableSeries b r) (m : ℕ) :
    supersolvableSeries b m ≤ supersolvableSeries b r := by
  by_cases hm : m ≤ r
  · exact supersolvableSeries_mono b hm
  · exact (supersolvableSeries_eq_of_succ_eq b hstab.symm m (by omega)).le

private lemma false_of_isNilpotent_iterMulRight {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
    {I M : Ideal K A} (hI : NonAssocAlgebra.IsNilpotent K I) {u v : A}
    (hu : u ∈ I) (hvu : v * u ∈ I) (hv_not : v ∉ M) {c : K} (hc : c ≠ 0)
    (hmul : v * u - c • v ∈ M) : False := by
  have hpow : ∀ m : ℕ, ∃ x ∈ rightPower K I (m + 1), (x : A) = iterMulRight u (v * u) m := by
    intro m
    induction m with
    | zero =>
      exact ⟨⟨v * u, hvu⟩, by rw [rightPower_one]; exact Submodule.mem_top,
        by rw [iterMulRight_zero]⟩
    | succ m ih =>
      obtain ⟨x, hx_rp, hx_eq⟩ := ih
      refine ⟨x * ⟨u, hu⟩, ?_, ?_⟩
      · rw [rightPower_succ K I (by omega)]
        exact mul_mem_mulSubmodule hx_rp Submodule.mem_top
      · change (x : A) * u = iterMulRight u (v * u) (m + 1)
        rw [hx_eq, iterMulRight_succ]
  obtain ⟨s, hs1, hs_bot⟩ := hI.isRightNilpotent
  obtain ⟨x, hx_rp, hx_eq⟩ := hpow (s - 1)
  rw [Nat.sub_add_cancel hs1, hs_bot, Submodule.mem_bot] at hx_rp
  have hzero : iterMulRight u v s = 0 := by
    have h1 : (x : A) = 0 := congrArg Subtype.val hx_rp
    rw [← Nat.sub_add_cancel hs1, ← iterMulRight_succ_start, ← hx_eq, h1]
  exact (iterMulRight_notMem_of_mul_sub_smul_mem hv_not hc hmul s).2 hzero

private lemma ideal_le_annihilatorIdeal_isRelativeSupersolvable {K B : Type*} [Field K]
    [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    [FiniteDimensional K B] {Q : Ideal K B} (hQ : Q ≤ annihilatorIdeal K B) :
    IsRelativeSupersolvable K Q := by
  let S : Set (Ideal K B) := {L | L ≤ Q ∧ Module.finrank K L.toSubmodule = 1}
  have hEq : Q = sSup S := le_antisymm (fun x hxQ ↦ by
    have hx_ann := (mem_annihilatorIdeal_iff K B).mp (hQ hxQ)
    by_cases hx0 : x = 0
    · rw [hx0]; exact (sSup S).zero_mem
    · let L : Ideal K B := Ideal.ofMulMem (K ∙ x)
        (fun a _ hy ↦ by
          rcases Submodule.mem_span_singleton.mp hy with ⟨_, rfl⟩
          rw [mul_smul_comm, (hx_ann a).2, smul_zero]; exact Submodule.zero_mem _)
        (fun _ hy a ↦ by
          rcases Submodule.mem_span_singleton.mp hy with ⟨_, rfl⟩
          rw [smul_mul_assoc, (hx_ann a).1, smul_zero]; exact Submodule.zero_mem _)
      have hLS : L ∈ S := ⟨fun y hy ↦ by
        change y ∈ K ∙ x at hy
        rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
        exact Q.smul_mem c hxQ,
        by change Module.finrank K (K ∙ x) = 1; exact finrank_span_singleton hx0⟩
      exact (le_sSup hLS : L ≤ sSup S) (Submodule.subset_span (Set.mem_singleton x)))
    (sSup_le fun _ hL ↦ hL.1)
  rw [hEq]
  exact isRelativeSupersolvable_sSup_oneDim S fun _ hL ↦ hL.2

end Auxiliary

/-! ### 2. Characterization of nilpotent ideals, sums, and maximality (`prop:nilp_series`,
`prop:sumsnil`, Theorem L427) -/

section SeriesNilpotencyAndMaximality

variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- **Proposition `prop:nilp_series`** (`frattini_evolution.tex:395-406`): for a two-sided ideal
`I` of a finite-dimensional evolution algebra with natural basis `b` and any term `N^k(E) ≤ I`
of the `E`-supersolvable nilpotent series (in particular the largest term contained in `I`), `I`
is nilpotent if and only if some right power of `I` lies in `N^k(E)` and `π_{N^k(E)}(w) ∈ N^k(E)`
for every `w ∈ I`. -/
theorem prop_nilp_series [FiniteDimensional K A] (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (I : Ideal K A) {k : ℕ} (hk_le : supersolvableSeries b k ≤ I) :
    NonAssocAlgebra.IsNilpotent K I ↔
      (∃ l : ℕ, (NonAssocAlgebra.rightPower K I l).map (Ideal.homToLinearMap I.subtype) ≤
        (supersolvableSeries b k).toSubmodule) ∧
      (∀ w ∈ I, supportProj b (supersolvableSeries b k).toSubmodule w ∈
        supersolvableSeries b k) := by
  have : Finite ι := Module.Finite.finite_basis b
  let N := supersolvableSeries b k
  constructor
  · intro hI
    refine ⟨?_, ?_⟩
    · obtain ⟨l, _, hl_bot⟩ := hI.isRightNilpotent
      refine ⟨l, ?_⟩
      rw [hl_bot, Submodule.map_bot]
      exact bot_le
    · intro w hwI
      by_contra hw_not
      obtain ⟨i, hi, v, _, hv1, hv0, c, hc, hmul⟩ :=
        exists_stepGenerator_mul_nonnilp_of_supportProj_notMem b hb hw_not
      have hvI : v ∈ I := hk_le (supersolvableSeries_mono b (by omega) hv1)
      exact false_of_isNilpotent_iterMulRight hI hwI (I.mul_mem_right hvI w) hv0 hc
        (by rw [hb.comm]; exact hmul)
  · rintro ⟨⟨l, hl⟩, hπ⟩
    let l' : ℕ := max l 1
    have hl'_ge : 1 ≤ l' := le_max_right l 1
    have hl'_eq : rightPower K I l' = rightPower K I l := by
      rcases l with _ | l
      · simp [l', rightPower_one]; rfl
      · simp [l']
    have hl'_le : (rightPower K I l').map (Ideal.homToLinearMap I.subtype) ≤ N.toSubmodule :=
      hl'_eq ▸ hl
    have hstep : ∀ j : ℕ,
        (rightPower K I (l' + j)).map (Ideal.homToLinearMap I.subtype) ≤
          (rightPower K N (j + 1)).map (Ideal.homToLinearMap N.subtype) := by
      intro j
      induction j with
      | zero =>
        rw [add_zero, zero_add, rightPower_one]
        intro z hz
        exact Submodule.mem_map.mpr ⟨⟨z, hl'_le hz⟩, Submodule.mem_top, rfl⟩
      | succ j ih =>
        rw [show l' + (j + 1) = (l' + j) + 1 by omega,
          rightPower_succ K I (by omega), rightPower_succ K N (by omega),
          Submodule.map_le_iff_le_comap, mulSubmodule_le_iff]
        intro x hx w _
        obtain ⟨u, hu_rp, hu_eq⟩ := Submodule.mem_map.mp (ih (Submodule.mem_map.mpr ⟨x, hx, rfl⟩))
        let πw : N := ⟨supportProj b N.toSubmodule w.1, hπ w.1 w.2⟩
        have hzero : u.1 * (w.1 - supportProj b N.toSubmodule w.1) = 0 :=
          (mul_eq_zero_of_sub_supportProj b hb N.toSubmodule w.1 u.2).2
        have hux : u.1 = x.1 := hu_eq
        have hmul_eq : ((x * w : I) : A) = ((u * πw : N) : A) := by
          change x.1 * w.1 = u.1 * πw.1
          rw [← hux]
          calc u.1 * w.1
              = u.1 * ((w.1 - supportProj b N.toSubmodule w.1) +
                  supportProj b N.toSubmodule w.1) := by rw [sub_add_cancel]
            _ = u.1 * (w.1 - supportProj b N.toSubmodule w.1) +
                  u.1 * supportProj b N.toSubmodule w.1 := mul_add _ _ _
            _ = u.1 * πw.1 := by rw [hzero, zero_add]
        refine Submodule.mem_map.mpr ⟨u * πw, mul_mem_mulSubmodule hu_rp Submodule.mem_top, ?_⟩
        exact hmul_eq.symm
    obtain ⟨s, hs1, hs_bot⟩ := (prop_nilp_super b hb k).2.isRightNilpotent
    have hbot_map : (rightPower K I (l' + (s - 1))).map (Ideal.homToLinearMap I.subtype) ≤ ⊥ := by
      have h := hstep (s - 1)
      rwa [Nat.sub_add_cancel hs1, hs_bot, Submodule.map_bot] at h
    have hrp_bot : rightPower K I (l' + (s - 1)) = ⊥ :=
      eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot K).mpr <| Subtype.ext <| by
        simpa using hbot_map (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
    exact isNilpotent_of_isRightNilpotent_of_comm (fun x y ↦ Subtype.ext (hb.comm x.1 y.1))
      ⟨l' + (s - 1), by omega, hrp_bot⟩

/-- **Proposition `prop:sumsnil`** (`frattini_evolution.tex:410-424`): for any term `N^r(E)` of the
`E`-supersolvable nilpotent series (in particular the stabilized term `snil(E)`) and any nilpotent
ideal `I` of `A`, the sum `I ⊔ N^r(E)` is also nilpotent. -/
theorem prop_sumsnil [FiniteDimensional K A] (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (r : ℕ) (I : Ideal K A) (hI : NonAssocAlgebra.IsNilpotent K I) :
    NonAssocAlgebra.IsNilpotent K (I ⊔ supersolvableSeries b r : Ideal K A) := by
  have : Finite ι := Module.Finite.finite_basis b
  let N := supersolvableSeries b r
  let S : Ideal K A := I ⊔ N
  have hN_le_S : N ≤ S := le_sup_right
  have hrp_sub : ∀ k ≥ 1, (rightPower K S k).map (Ideal.homToLinearMap S.subtype) ≤
      (rightPower K I k).map (Ideal.homToLinearMap I.subtype) ⊔ N.toSubmodule := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    clear hk
    induction m with
    | zero =>
      rw [rightPower_one, rightPower_one]
      intro z hz
      rcases Submodule.mem_map.mp hz with ⟨x, _, rfl⟩
      have hxS : (x : A) ∈ I.toSubmodule ⊔ N.toSubmodule := x.2
      rcases Submodule.mem_sup.mp hxS with ⟨a, ha, n, hn, han⟩
      refine Submodule.mem_sup.mpr ⟨a, Submodule.mem_map.mpr ⟨⟨a, ha⟩, Submodule.mem_top, rfl⟩,
        n, hn, han⟩
    | succ m ih =>
      rw [rightPower_succ K S (by omega), rightPower_succ K I (by omega),
        Submodule.map_le_iff_le_comap, mulSubmodule_le_iff]
      intro x hx y _
      have hx_mem : (x : A) ∈ (rightPower K I (m + 1)).map (Ideal.homToLinearMap I.subtype) ⊔
          N.toSubmodule := ih (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
      rcases Submodule.mem_sup.mp hx_mem with ⟨a, ha, n₁, hn₁, ha_eq⟩
      rcases Submodule.mem_map.mp ha with ⟨x', hx', rfl⟩
      have hyS : (y : A) ∈ I.toSubmodule ⊔ N.toSubmodule := y.2
      rcases Submodule.mem_sup.mp hyS with ⟨b₀, hb₀, n₂, hn₂, hb_eq⟩
      have hprod : ((x * y : S) : A) =
          ((x' * ⟨b₀, hb₀⟩ : I) : A) + (x'.1 * n₂ + n₁ * b₀ + n₁ * n₂) := by
        change x.1 * y.1 = x'.1 * b₀ + (x'.1 * n₂ + n₁ * b₀ + n₁ * n₂)
        rw [Ideal.homToLinearMap_apply, Ideal.subtype_apply] at ha_eq
        rw [← ha_eq, ← hb_eq, add_mul, mul_add, mul_add, add_assoc, add_assoc]
      rw [Submodule.mem_comap, Ideal.homToLinearMap_apply, Ideal.subtype_apply, hprod]
      refine Submodule.mem_sup.mpr ⟨((x' * ⟨b₀, hb₀⟩ : I) : A),
        Submodule.mem_map.mpr ⟨x' * ⟨b₀, hb₀⟩, mul_mem_mulSubmodule hx' Submodule.mem_top, rfl⟩,
        x'.1 * n₂ + n₁ * b₀ + n₁ * n₂,
        N.add_mem (N.add_mem (N.mul_mem_left _ hn₂) (N.mul_mem_right hn₁ _))
          (N.mul_mem_right hn₁ _), rfl⟩
  rw [prop_nilp_series b hb S hN_le_S]
  refine ⟨?_, ?_⟩
  · obtain ⟨l, hl1, hl_bot⟩ := hI.isRightNilpotent
    refine ⟨l, ?_⟩
    have h := hrp_sub l hl1
    rwa [hl_bot, Submodule.map_bot, bot_sup_eq] at h
  · intro w hwS
    have hw_sup : w ∈ I.toSubmodule ⊔ N.toSubmodule := hwS
    rcases Submodule.mem_sup.mp hw_sup with ⟨u, huI, n, hnN, rfl⟩
    rw [map_add, supportProj_eq_self_of_mem b hnN]
    refine N.add_mem ?_ hnN
    by_contra hu_not
    obtain ⟨_, _, v, _, _, hv0, c, hc, hmul⟩ :=
      exists_stepGenerator_mul_nonnilp_of_supportProj_notMem b hb hu_not
    exact false_of_isNilpotent_iterMulRight hI huI (I.mul_mem_left v huI) hv0 hc
      (by rw [hb.comm]; exact hmul)

/-- **Theorem L427 (`frattini_evolution.tex:427-434`)**: if `N^r(E)` is the stabilized term of
the `E`-supersolvable nilpotent series (`N^{r+1}(E) = N^r(E)`), then `N^r(E)` is the largest
`E`-supersolvable nilpotent ideal of `A`. -/
theorem thm_snil_largest [FiniteDimensional K A] (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    {r : ℕ} (hstab : supersolvableSeries b (r + 1) = supersolvableSeries b r) :
    IsRelativeSupersolvable K (supersolvableSeries b r) ∧
      NonAssocAlgebra.IsNilpotent K (supersolvableSeries b r) ∧
      ∀ I : Ideal K A, IsRelativeSupersolvable K I → NonAssocAlgebra.IsNilpotent K I →
        I ≤ supersolvableSeries b r := by
  have : Finite ι := Module.Finite.finite_basis b
  let N := supersolvableSeries b r
  have hN_prop := prop_nilp_super b hb r
  have hN_max : ∀ J₀ : Ideal K A, IsRelativeSupersolvable K J₀ →
      NonAssocAlgebra.IsNilpotent K J₀ → N ≤ J₀ → J₀ = N := by
    intro J₀ hJ₀_sup hJ₀_nil hNJ₀
    by_contra hne
    have hQ_ne : J₀.mapOfSurjective N.mkQ_surjective ≠ ⊥ := by
      intro hbot
      apply hne
      refine le_antisymm (fun x hxJ₀ ↦ ?_) hNJ₀
      have hmk : N.mkQ x ∈ J₀.mapOfSurjective N.mkQ_surjective :=
        Ideal.mem_mapOfSurjective.mpr ⟨x, hxJ₀, rfl⟩
      rw [hbot, NonAssocAlgebra.Ideal.mem_bot, Ideal.mkQ_eq_zero_iff] at hmk
      exact hmk
    obtain ⟨Q, hQJ₀, hQdim⟩ := (hJ₀_sup.quotient N).exists_oneDim_ideal hQ_ne
    let J : Ideal K A := Q.comap N.mkQ
    have hNJ : N ≤ J := fun x hx ↦ by
      rw [show (x ∈ J) ↔ N.mkQ x ∈ Q from Iff.rfl, Ideal.mkQ_eq_zero_iff.mpr hx]
      exact Q.zero_mem
    have hJJ₀ : J ≤ J₀ := fun x hx ↦ by
      rcases Ideal.mem_mapOfSurjective.mp (hQJ₀ hx) with ⟨z, hzJ₀, hzx⟩
      rw [Ideal.homToLinearMap_apply] at hzx
      have hdiff : x - z ∈ N := Ideal.mkQ_eq_zero_iff.mp (by rw [map_sub, hzx, sub_self])
      simpa only [sub_add_cancel] using J₀.add_mem (hNJ₀ hdiff) hzJ₀
    have hJ_nil : NonAssocAlgebra.IsNilpotent K J := isNilpotent_of_le hJJ₀ hJ₀_nil
    have hQ_ne_bot : Q.toSubmodule ≠ ⊥ := fun hbot ↦ by
      have h0 := finrank_bot K (A ⧸ N)
      rw [← hbot, hQdim] at h0
      omega
    obtain ⟨q, hqQ, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ_ne_bot
    obtain ⟨y, rfl⟩ := N.mkQ_surjective q
    have hyJ : y ∈ J := hqQ
    have hπN : supportProj b N.toSubmodule y ∈ N :=
      ((prop_nilp_series b hb J hNJ).mp hJ_nil).2 y hyJ
    let w : A := y - supportProj b N.toSubmodule y
    have hwJ : w ∈ J := sub_mem hyJ (hNJ hπN)
    have hw_notN : w ∉ N := fun hwN ↦ hq0 <| by
      rw [Ideal.mkQ_eq_zero_iff]
      simpa only [w, sub_add_cancel] using N.add_mem hwN hπN
    have hmkw_ne : N.mkQ w ≠ 0 := fun h0 ↦ hw_notN (Ideal.mkQ_eq_zero_iff.mp h0)
    have : FiniteDimensional K (A ⧸ N) :=
      inferInstanceAs (FiniteDimensional K (A ⧸ N.toSubmodule))
    have hQ_span : Q.toSubmodule = K ∙ N.mkQ w :=
      (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr
          (Set.singleton_subset_iff.mpr (show N.mkQ w ∈ Q.toSubmodule from hwJ)))
        (by rw [hQdim, finrank_span_singleton hmkw_ne])).symm
    have hw_sq : w * w ∈ N := by
      have hmulQ : N.mkQ w * N.mkQ w ∈ Q.toSubmodule := Q.mul_mem_right hwJ (N.mkQ w)
      rw [hQ_span, Submodule.mem_span_singleton] at hmulQ
      obtain ⟨c, hc⟩ := hmulQ
      by_cases hc0 : c = 0
      · rw [← Ideal.mkQ_eq_zero_iff, map_mul, ← hc, hc0, zero_smul]
      · exfalso
        let wJ : J := ⟨w, hwJ⟩
        have hpow_mk : ∀ m ≥ 1, N.mkQ ((principalPow wJ m : J) : A) = c ^ (m - 1) • N.mkQ w := by
          intro m hm
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
          clear hm
          induction d with
          | zero => simp [wJ]
          | succ d ih =>
            rw [principalPow_succ wJ (by omega)]
            change N.mkQ (((principalPow wJ (d + 1) : J) : A) * w) = _
            rw [map_mul, ih, smul_mul_assoc, ← hc, smul_smul]
            rw [show (d + 1 - 1 : ℕ) = d by omega, show (d + 1 + 1 - 1 : ℕ) = d + 1 by omega,
              pow_succ, mul_comm]
        obtain ⟨m, hm1, hm0⟩ := hJ_nil.isRightNilpotent.isPrincipalNil wJ
        have h0 : (0 : A ⧸ N) = c ^ (m - 1) • N.mkQ w := by
          have h := hpow_mk m hm1
          rw [hm0] at h
          simpa using h
        exact hmkw_ne ((smul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero _ hc0))
    have hJ_eq : (K ∙ w) ⊔ N.toSubmodule = J.toSubmodule := by
      refine le_antisymm (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwJ)) hNJ)
        fun z hzJ ↦ ?_
      have hzq : N.mkQ z ∈ Q.toSubmodule := hzJ
      rw [hQ_span, Submodule.mem_span_singleton] at hzq
      obtain ⟨c, hc⟩ := hzq
      have hdiff : z - c • w ∈ N :=
        Ideal.mkQ_eq_zero_iff.mp (by rw [map_sub, map_smul, hc, sub_self])
      exact Submodule.mem_sup.mpr ⟨c • w, Submodule.smul_mem _ c (Submodule.subset_span rfl),
        z - c • w, hdiff, add_sub_cancel _ _⟩
    have hw_gen : IsStepGenerator b N w := by
      rw [isStepGenerator_iff_disjoint]
      exact ⟨hw_notN, hw_sq, supportProj_sub_disjoint_support b N.toSubmodule y,
        hJ_eq.symm ▸ J.isTwoSidedIdealSubmodule_toSubmodule⟩
    have hw_in_N : w ∈ N := by
      change w ∈ supersolvableSeries b r
      rw [← hstab, supersolvableSeries_succ]
      exact stepIdeal_le_supersolvableStep b N w hw_gen (mem_stepIdeal_self b hb N w hw_gen)
    exact hw_notN hw_in_N
  refine ⟨hN_prop.1, hN_prop.2, fun I hI_sup hI_nil ↦ ?_⟩
  have hsup_eq : I ⊔ N = N :=
    hN_max (I ⊔ N) (hI_sup.sup hN_prop.1) (prop_sumsnil b hb r I hI_nil) le_sup_right
  exact le_sup_left.trans hsup_eq.le

end SeriesNilpotencyAndMaximality

/-! ### 3. The supersolvable nilradical `snil(E)` (Definition L439) -/

section SupersolvableNilradical

/-- **Definition L439 (`frattini_evolution.tex:439-441`)**: the supersolvable nilradical
`snil(A)` of a non-associative `K`-algebra `A`, defined as the supremum of all `A`-supersolvable
nilpotent ideals of `A`. -/
noncomputable def supersolvableNilradical (K A : Type*) [Field K] [NonUnitalNonAssocRing A]
    [Module K A] : Ideal K A :=
  sSup {I : Ideal K A | IsRelativeSupersolvable K I ∧ NonAssocAlgebra.IsNilpotent K I}

/-- Unfolding characterization of `supersolvableNilradical`. -/
theorem supersolvableNilradical_def (K A : Type*) [Field K] [NonUnitalNonAssocRing A]
    [Module K A] :
    supersolvableNilradical K A =
      sSup {I : Ideal K A | IsRelativeSupersolvable K I ∧ NonAssocAlgebra.IsNilpotent K I} := by
  rw [supersolvableNilradical]

/-- Every `A`-supersolvable nilpotent ideal is contained in `supersolvableNilradical K A`. -/
theorem le_supersolvableNilradical {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] {I : Ideal K A} (hI_sup : IsRelativeSupersolvable K I)
    (hI_nil : NonAssocAlgebra.IsNilpotent K I) :
    I ≤ supersolvableNilradical K A := by
  rw [supersolvableNilradical_def]
  exact le_sSup ⟨hI_sup, hI_nil⟩

/-- When the `E`-supersolvable nilpotent series stabilizes at `r`
(`supersolvableSeries b (r + 1) = supersolvableSeries b r`), `supersolvableNilradical K A`
coincides with `supersolvableSeries b r`. -/
theorem supersolvableNilradical_eq_supersolvableSeries_of_stabilizes {ι K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {r : ℕ}
    (hstab : supersolvableSeries b (r + 1) = supersolvableSeries b r) :
    supersolvableNilradical K A = supersolvableSeries b r := by
  have hthm := thm_snil_largest b hb hstab
  refine le_antisymm ?_ (le_supersolvableNilradical hthm.1 hthm.2.1)
  rw [supersolvableNilradical_def]
  exact sSup_le fun I hI ↦ hthm.2.2 I hI.1 hI.2

/-- In a finite-dimensional evolution algebra, `supersolvableNilradical K A` is `A`-supersolvable.
-/
theorem isRelativeSupersolvable_supersolvableNilradical {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hEvo : IsEvolutionAlgebra K A) :
    IsRelativeSupersolvable K (supersolvableNilradical K A) := by
  obtain ⟨ι, b, hb⟩ := hEvo
  obtain ⟨r, _, hstab⟩ := exists_supersolvableSeries_stabilizes b
  rw [supersolvableNilradical_eq_supersolvableSeries_of_stabilizes b hb
    (hstab (r + 1) (Nat.le_succ r))]
  exact (prop_nilp_super b hb r).1

/-- In a finite-dimensional evolution algebra, `supersolvableNilradical K A` is nilpotent. -/
theorem isNilpotent_supersolvableNilradical {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hEvo : IsEvolutionAlgebra K A) :
    NonAssocAlgebra.IsNilpotent K (supersolvableNilradical K A) := by
  obtain ⟨ι, b, hb⟩ := hEvo
  obtain ⟨r, _, hstab⟩ := exists_supersolvableSeries_stabilizes b
  rw [supersolvableNilradical_eq_supersolvableSeries_of_stabilizes b hb
    (hstab (r + 1) (Nat.le_succ r))]
  exact (prop_nilp_super b hb r).2

/-- Characterization of ideals contained in `supersolvableNilradical K A` for a
finite-dimensional evolution algebra. -/
theorem le_supersolvableNilradical_iff {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hEvo : IsEvolutionAlgebra K A) (I : Ideal K A) :
    I ≤ supersolvableNilradical K A ↔
      IsRelativeSupersolvable K I ∧ NonAssocAlgebra.IsNilpotent K I :=
  ⟨fun hle ↦ ⟨(isRelativeSupersolvable_supersolvableNilradical hEvo).of_le hle,
      isNilpotent_of_le hle (isNilpotent_supersolvableNilradical hEvo)⟩,
   fun ⟨hsup, hnil⟩ ↦ le_supersolvableNilradical hsup hnil⟩

/-- Every term `supersolvableSeries b i` of the `E`-supersolvable nilpotent series lies inside
`supersolvableNilradical K A`. -/
theorem supersolvableSeries_le_supersolvableNilradical {ι K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (i : ℕ) :
    supersolvableSeries b i ≤ supersolvableNilradical K A :=
  le_supersolvableNilradical (prop_nilp_super b hb i).1 (prop_nilp_super b hb i).2

/-- The one-dimensional abelian socle `Asoc₁(A)` is contained in `supersolvableNilradical K A`. -/
theorem oneDimAbelianSocle_le_supersolvableNilradical {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] :
    oneDimAbelianSocle K A ≤ supersolvableNilradical K A := by
  refine le_supersolvableNilradical isRelativeSupersolvable_oneDimAbelianSocle ?_
  refine ⟨2, by omega, ?_⟩
  rw [lowerPower_two, squareSubmodule_def, eq_bot_iff, mulSubmodule_le_iff]
  intro x _ y _
  rw [Submodule.mem_bot]
  exact Subtype.ext (isAbelian_oneDimAbelianSocle x.1 x.2 y.1 y.2)

/-- Every term of the upper annihilating series in a finite-dimensional non-associative algebra is
relatively supersolvable. -/
theorem isRelativeSupersolvable_upperAnnihilatingIdeal {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (n : ℕ) :
    IsRelativeSupersolvable K (upperAnnihilatingIdeal K A n) := by
  induction n with
  | zero =>
    rw [upperAnnihilatingIdeal_zero]
    exact isRelativeSupersolvable_bot K
  | succ n ih =>
    let U := upperAnnihilatingIdeal K A n
    refine IsRelativeSupersolvable.of_quotient (upperAnnihilatingIdeal_mono K A (Nat.le_succ n))
      ih ?_
    have : FiniteDimensional K (A ⧸ U) :=
      inferInstanceAs (FiniteDimensional K (A ⧸ U.toSubmodule))
    refine ideal_le_annihilatorIdeal_isRelativeSupersolvable fun y hy ↦ ?_
    rcases Ideal.mem_mapOfSurjective.mp hy with ⟨x, hx, rfl⟩
    rw [mem_annihilatorIdeal_iff]
    intro q
    obtain ⟨a, rfl⟩ := U.mkQ_surjective q
    rw [← Ideal.mem_toSubmodule, toSubmodule_upperAnnihilatingIdeal] at hx
    have hxa : x * a ∈ upperAnnihilatingSeries K A n ∧ a * x ∈ upperAnnihilatingSeries K A n :=
      (mem_upperAnnihilatingSeries_succ_iff n x).mp hx a
    change U.mkQ x * U.mkQ a = 0 ∧ U.mkQ a * U.mkQ x = 0
    rw [← map_mul U.mkQ, ← map_mul U.mkQ, Ideal.mkQ_eq_zero_iff, Ideal.mkQ_eq_zero_iff]
    dsimp only [U]
    exact ⟨by rw [← Ideal.mem_toSubmodule, toSubmodule_upperAnnihilatingIdeal]; exact hxa.1,
      by rw [← Ideal.mem_toSubmodule, toSubmodule_upperAnnihilatingIdeal]; exact hxa.2⟩

/-- In a finite-dimensional algebra, `basicNilradical K A ≤ supersolvableNilradical K A`. -/
theorem basicNilradical_le_supersolvableNilradical {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] :
    basicNilradical K A ≤ supersolvableNilradical K A := by
  obtain ⟨r, _, hstab⟩ := exists_upperAnnihilatingIdeal_stabilizes (K := K) (A := A)
  rw [basicNilradical_eq_upperAnnihilatingIdeal_of_stabilizes (hstab (r + 1) (Nat.le_succ r)).symm]
  exact le_supersolvableNilradical (isRelativeSupersolvable_upperAnnihilatingIdeal r)
    (isNilpotent_upperAnnihilatingIdeal r)

/-- For a finite-dimensional abelian algebra `A`, `supersolvableNilradical K A = ⊤`. -/
theorem supersolvableNilradical_eq_top_of_isAbelian {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [FiniteDimensional K A]
    (h : NonAssocAlgebra.IsAbelian K A) :
    supersolvableNilradical K A = ⊤ := by
  refine le_antisymm le_top (le_supersolvableNilradical ?_ ?_)
  · rw [← isSupersolvable_iff_isRelativeSupersolvable_top]
    exact isSupersolvable_of_finrank_squareSubmodule_le_one
      (by rw [(isAbelian_iff K A).mp h, finrank_bot]; omega)
  · rw [isNilpotent_top_iff]
    exact ⟨2, by omega, by rw [lowerPower_two]; exact (isAbelian_iff K A).mp h⟩

/-- The supersolvable nilradical transports functorially along non-unital algebra isomorphisms.
-/
theorem supersolvableNilradical_map {K A B : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [NonUnitalNonAssocRing B] [Module K B] (e : A ≃ₙₐ[K] B) :
    (supersolvableNilradical K A).mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective =
      supersolvableNilradical K B := by
  let f : A →ₙₐ[K] B := e.toNonUnitalAlgHom
  let hf : Function.Surjective f := e.surjective
  let iso : Ideal K A ≃o Ideal K B :=
    { toFun := fun I ↦ I.mapOfSurjective hf
      invFun := fun J ↦ J.comap f
      left_inv := fun I ↦ Ideal.toSubmodule_injective (by
        simpa [Ideal.toSubmodule_comap, Ideal.toSubmodule_mapOfSurjective] using
          Submodule.comap_map_eq_of_injective e.injective (p := I.toSubmodule))
      right_inv := fun J ↦ Ideal.toSubmodule_injective (by
        simpa [Ideal.toSubmodule_comap, Ideal.toSubmodule_mapOfSurjective] using
          Submodule.map_comap_eq_of_surjective hf (p := J.toSubmodule))
      map_rel_iff' := fun {I₁ I₂} ↦ by
        change I₁.mapOfSurjective hf ≤ I₂.mapOfSurjective hf ↔ I₁ ≤ I₂
        rw [← Ideal.toSubmodule_le_toSubmodule, ← Ideal.toSubmodule_le_toSubmodule,
          Ideal.toSubmodule_mapOfSurjective, Ideal.toSubmodule_mapOfSurjective]
        exact Submodule.map_le_map_iff_of_injective
          (show Function.Injective (Ideal.homToLinearMap f) from e.injective)
          I₁.toSubmodule I₂.toSubmodule }
  have hnil : ∀ I : Ideal K A,
      NonAssocAlgebra.IsNilpotent K (iso I) ↔ NonAssocAlgebra.IsNilpotent K I := fun I ↦ by
    let eI : I ≃ₙₐ[K] (I.mapOfSurjective hf) :=
      { toFun := fun x ↦ ⟨e x.1, Ideal.mem_mapOfSurjective.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          rcases Ideal.mem_mapOfSurjective.mp y.2 with ⟨x, hx, hxy⟩
          exact ((e.symm_apply_apply x).symm.trans (congrArg e.symm hxy)) ▸ hx⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        map_mul' := fun x y ↦ Subtype.ext (map_mul e x.1 y.1)
        map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul e r x.1) }
    exact (isNilpotent_congr eI).symm
  change iso (supersolvableNilradical K A) = supersolvableNilradical K B
  rw [supersolvableNilradical_def, supersolvableNilradical_def, map_sSup]
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨I, ⟨hIsup, hInil⟩, rfl⟩
    exact le_sSup ⟨(isRelativeSupersolvable_map_iff e I).mpr hIsup, (hnil I).mpr hInil⟩
  · rintro J ⟨hJsup, hJnil⟩
    have hJsup' : IsRelativeSupersolvable K (iso (iso.symm J)) := by
      rw [iso.apply_symm_apply J]; exact hJsup
    have hI : iso.symm J ∈
        {I : Ideal K A | IsRelativeSupersolvable K I ∧ NonAssocAlgebra.IsNilpotent K I} :=
      ⟨(isRelativeSupersolvable_map_iff e (iso.symm J)).mp hJsup',
        (hnil (iso.symm J)).mp ((iso.apply_symm_apply J).symm ▸ hJnil)⟩
    exact (iso.apply_symm_apply J) ▸ le_sSup (Set.mem_image_of_mem iso hI)

end SupersolvableNilradical

/-! ### 4. Comparison with the nilradical and abelian socle (`cor:snil_max`) -/

section ComparisonWithNilradical

/-- **Remark L473 (`frattini_evolution.tex:473`)**: for any finite-dimensional evolution algebra
`A ∈ 𝒯_K`, the supersolvable nilradical coincides with the nilradical: `snil(A) = nil(A)`. -/
theorem snil_eq_nilradical_of_isFamilyT {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hT : IsFamilyT K A) :
    supersolvableNilradical K A = nilradical K A := by
  have huniq : HasUniqueMaximalNilpotentIdeal K A := th_nilrad_dim1 hT
  have hEvo : IsEvolutionAlgebra K A := ((isFamilyT_iff K A).mp hT).1
  refine le_antisymm
    (le_nilradical_of_isNilpotent huniq (isNilpotent_supersolvableNilradical hEvo)) ?_
  exact le_supersolvableNilradical
    (hT.isSupersolvable.isRelativeSupersolvable (nilradical K A))
    ((isMaximalNilpotentIdeal_iff K A _).mp (isMaximalNilpotentIdeal_nilradical huniq)).1

/-- **Corollary `cor:snil_max`** (`frattini_evolution.tex:475-481`): in a finite-dimensional
evolution algebra `A`, `A` has a unique maximal nilpotent ideal equal to `snil(A)` if and only if
`snil(A)` is a maximal nilpotent ideal of `A`. -/
theorem cor_snil_max {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hEvo : IsEvolutionAlgebra K A) :
    (HasUniqueMaximalNilpotentIdeal K A ∧ nilradical K A = supersolvableNilradical K A) ↔
      IsMaximalNilpotentIdeal K A (supersolvableNilradical K A) := by
  constructor
  · rintro ⟨huniq, hnil⟩
    exact hnil ▸ isMaximalNilpotentIdeal_nilradical huniq
  · intro hmax
    obtain ⟨ι, b, hb⟩ := hEvo
    obtain ⟨r, _, hstab⟩ := exists_supersolvableSeries_stabilizes b
    have hstab' : supersolvableSeries b (r + 1) = supersolvableSeries b r :=
      hstab (r + 1) (Nat.le_succ r)
    have hS_eq : supersolvableNilradical K A = supersolvableSeries b r :=
      supersolvableNilradical_eq_supersolvableSeries_of_stabilizes b hb hstab'
    have huniq : HasUniqueMaximalNilpotentIdeal K A := by
      rw [hasUniqueMaximalNilpotentIdeal_iff]
      have hmax' := (isMaximalNilpotentIdeal_iff K A (supersolvableNilradical K A)).mp hmax
      refine ⟨supersolvableNilradical K A, hmax, fun I hI ↦ ?_⟩
      have hI' := (isMaximalNilpotentIdeal_iff K A I).mp hI
      have hIS_nil :
          NonAssocAlgebra.IsNilpotent K (I ⊔ supersolvableNilradical K A : Ideal K A) := by
        rw [hS_eq]
        exact prop_sumsnil b hb _ I hI'.1
      have hIS_S : I ⊔ supersolvableNilradical K A = supersolvableNilradical K A :=
        hmax'.2 _ hIS_nil le_sup_right
      have hIS_I : I ⊔ supersolvableNilradical K A = I := hI'.2 _ hIS_nil le_sup_left
      exact hIS_I.symm.trans hIS_S
    exact ⟨huniq, nilradical_eq_of_isMaximalNilpotentIdeal huniq hmax⟩

/-- **Remark L495 (`frattini_evolution.tex:495`)**: in any finite-dimensional evolution algebra `A`,
`snil(A) ⊓ Asoc(A) = Asoc₁(A)`. -/
theorem snil_inf_abelianSocle_eq_oneDimAbelianSocle {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hEvo : IsEvolutionAlgebra K A) :
    supersolvableNilradical K A ⊓ abelianSocle K A = oneDimAbelianSocle K A :=
  inf_abelianSocle_eq_oneDimAbelianSocle_of_isRelativeSupersolvable
    (isRelativeSupersolvable_supersolvableNilradical hEvo)
    oneDimAbelianSocle_le_supersolvableNilradical

end ComparisonWithNilradical

end Papers.arxiv_2507_01935
