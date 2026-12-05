module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofeng Guan, Gaojun Luo, Lan Luo,
   Yangyang Fei, Hong Wang, "Generalized Repetition Codes and Their Application to HARQ",
   arXiv:2511.15207 (v1), https://arxiv.org/abs/2511.15207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15207.HierarchyDecoding
public import TauCeti.GroupTheory.Perm.Basic

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds and Non-Existence Results for Type-I Generalized Repetition Codes

Projective column-multiplicity Griesmer refinements, counterexamples to the unguarded multi-wrap
and small-length pigeonhole claims, non-existence of $2$-block Type-I GRCs at $b$-symbol Griesmer
parameters, and the cycle-decomposition Singleton upper bound on the SBDH of regular Type-I GRCs
(`arXiv:2511.15207v1`, proved under standard Lean axioms):

* **Positive residue**: `posMod`, `posMod_def`, `posMod_pos`, `posMod_le`, `posMod_eq_self`,
  `div_mul_add_posMod`, and `posMod_le_self`.
* **Improved Griesmer bounds & non-existence**: `typeIGRCCode_pigeonhole_griesmer`,
  `typeIGRCCode_improved_griesmer_lt`, `typeIGRCCode_improved_griesmer_eq`,
  `counterexample_theorem1_part1_eps_pos`, `counterexample_theorem1_part2_eps_zero`, and
  `example2_nonexistence_typeIGRC`.
* **Cycle-length SBDH Singleton bound**: `maxCycleLen`, `maxCycleLen_def`,
  `maxCycleLen_eq_sup_orbit_ncard`, `maxCycleLen_le`, `maxCycleLen_cyclicShiftPerm`,
  `subBlockMinDist_regularTypeIGRC_le`, and `exists_sharp_subBlockMinDist_regularTypeIGRC`.

## Source correspondence & errata

* Section IV.A of `arXiv:2511.15207v1`: Theorem 1 (`\label{non-existence of $b$-symbol codes}`,
  lines 1026–1085), Example 2 (lines 1093–1100), regular Type-I GRC cycle
  decomposition (`\label{Eq_regular}`, lines 1104–1111), and Theorem 2
  (`\label{Theo_MDS_bound}`, lines 1116–1148).
* In Theorem 1, with $s = \mathrm{posMod}(t, N_m)$
  for $t = \lceil q^{m-1} d_m / q^{k-1} \rceil$: Part (1) for $\epsilon \ge 1$ is refuted on a
  regular non-degenerate $[(4, 2), 2, 4]_2$ Type-I GRC (`counterexample_theorem1_part1_eps_pos`)
  and repaired by `typeIGRCCode_improved_griesmer_lt`; Part (2) ($s = m$) under $m n^* > N_k$ is
  refuted at $\epsilon = 0$ on a regular non-degenerate $[(2, 2), 2, 2]_2$ Type-I GRC
  (`counterexample_theorem1_part2_eps_zero`) and repaired by `typeIGRCCode_improved_griesmer_eq`.
  See `README.md#formalization-notes`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2511_15207

/-! ### 1. Positive 1-based modular residue `posMod` -/

section PosMod

/-- The $1$-based positive modular residue `((a - 1) % M) + 1`, in `{1, ..., M}` for `1 ≤ M`. -/
def posMod (a M : ℕ) : ℕ := (a - 1) % M + 1

/-- Definitional expansion of `posMod`. -/
theorem posMod_def (a M : ℕ) : posMod a M = (a - 1) % M + 1 := by rfl

/-- `posMod a M` is always at least `1`. -/
theorem posMod_pos (a M : ℕ) : 1 ≤ posMod a M := Nat.le_add_left 1 _

/-- For `1 ≤ M`, `posMod a M ≤ M`. -/
theorem posMod_le (a : ℕ) {M : ℕ} (hM : 1 ≤ M) : posMod a M ≤ M :=
  Nat.succ_le_of_lt (Nat.mod_lt (a - 1) hM)

/-- When `1 ≤ a ≤ M`, `posMod a M = a`. -/
@[simp] theorem posMod_eq_self {a M : ℕ} (ha : 1 ≤ a) (haM : a ≤ M) : posMod a M = a := by
  rw [posMod_def, Nat.mod_eq_of_lt (by omega)]; omega

/-- Division-with-positive-remainder identity `((a - 1) / M) * M + posMod a M = a` for `1 ≤ a`. -/
theorem div_mul_add_posMod {a : ℕ} (ha : 1 ≤ a) (M : ℕ) : (a - 1) / M * M + posMod a M = a := by
  have hdiv := Nat.div_add_mod (a - 1) M
  rw [mul_comm M ((a - 1) / M)] at hdiv; rw [posMod_def]; omega

/-- For `1 ≤ a`, `posMod a M ≤ a`. -/
theorem posMod_le_self {a : ℕ} (ha : 1 ≤ a) (M : ℕ) : posMod a M ≤ a := by
  have h := div_mul_add_posMod ha M; omega

end PosMod

/-! ### 2. Improved Griesmer bounds for Type-I GRCs (Theorem 1, counterexamples, and Example 2) -/

section ImprovedGriesmerTypeI

private lemma vecMulLinear_typeIGRCGenMatrix_injective {F : Type*} [Field F] {k m n : ℕ}
    (hm : 0 < m) {G : Matrix (Fin k) (Fin n) F} (hG : LinearIndependent F G.row)
    {A : Fin m → Matrix (Fin n) (Fin n) F} (hA : IsTypeIGRC A) :
    Function.Injective (typeIGRCGenMatrix G A).vecMulLinear := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have hu0 : u ᵥ* G = 0 := funext fun j ↦ by
    have hj := congrFun hu (finProdFinEquiv (⟨0, hm⟩, j))
    have hmul : (u ᵥ* typeIGRCGenMatrix G A) (finProdFinEquiv (⟨0, hm⟩, j)) =
        (u ᵥ* (G * A ⟨0, hm⟩)) j := by simp [Matrix.vecMul_apply, dotProduct]
    rwa [Matrix.vecMulLinear_apply, hmul, ((isTypeIGRC_def A).mp hA).1 hm, Matrix.mul_one] at hj
  exact funext (Fintype.linearIndependent_iff.mp hG u (funext fun j ↦ by
    simpa [Matrix.vecMul_apply, dotProduct] using congrFun hu0 j))

private def dotLinear {F : Type*} [CommSemiring F] {k : ℕ} (w : Fin k → F) : (Fin k → F) →ₗ[F] F :=
  { toFun := fun u ↦ u ⬝ᵥ w, map_add' := fun x y ↦ add_dotProduct x y w
    map_smul' := fun _ _ ↦ by simp [smul_dotProduct] }

private lemma finrank_ker_dotLinear {F : Type*} [Field F] {k : ℕ} {w : Fin k → F} (hw : w ≠ 0) :
    Module.finrank F (LinearMap.ker (dotLinear w)) = k - 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  have hsurj : Function.Surjective (dotLinear w) := fun a ↦ ⟨(a * (w i₀)⁻¹) • Pi.single i₀ 1, by
    change ((a * (w i₀)⁻¹) • Pi.single i₀ (1 : F)) ⬝ᵥ w = a
    rw [smul_dotProduct, dotProduct, Finset.sum_eq_single i₀]
    · simp only [Pi.single_eq_same, one_mul, smul_eq_mul, mul_assoc,
        inv_mul_cancel₀ (hi₀ : w i₀ ≠ 0), mul_one]
    · intro j _ hj; simp only [Pi.single_eq_of_ne hj, zero_mul]
    · exact fun h ↦ False.elim (h (Finset.mem_univ i₀))⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (dotLinear w)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn; omega

private lemma projExpandMap_vecMul_typeIGRCGenMatrix {F : Type*} [Field F] {k m n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (A : Fin m → Matrix (Fin n) (Fin n) F)
    (u : Fin k → F) (pj : Projectivization F (Fin m → F) × Fin n) :
    projExpandMap F m n (u ᵥ* typeIGRCGenMatrix G A) pj =
      u ⬝ᵥ fun i ↦ projExpandGenMatrix (fun r ↦ G * A r) i pj := by
  rcases pj with ⟨p, j⟩; rw [projExpandMap_apply, dotProduct]
  have lhs_eq : (∑ r : Fin m, p.rep r * (u ᵥ* typeIGRCGenMatrix G A) (finProdFinEquiv (r, j))) =
      ∑ r : Fin m, ∑ i : Fin k, p.rep r * (u i * (G * A r) i j) :=
    Finset.sum_congr rfl fun r _ ↦ by
      have hv : (u ᵥ* typeIGRCGenMatrix G A) (finProdFinEquiv (r, j)) =
          ∑ i : Fin k, u i * (G * A r) i j := by simp [Matrix.vecMul_apply, dotProduct]
      rw [hv, Finset.mul_sum]
  have rhs_eq : (∑ i : Fin k, u i * projExpandGenMatrix (fun r ↦ G * A r) i (p, j)) =
      ∑ i : Fin k, ∑ r : Fin m, u i * (p.rep r * (G * A r) i j) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [projExpandGenMatrix_apply, Finset.mul_sum]
  rw [lhs_eq, rhs_eq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

private noncomputable def colSpanFinset {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n : ℕ} [Fintype (Projectivization F (Fin m → F))]
    (G : Matrix (Fin k) (Fin n) F) (A : Fin m → Matrix (Fin n) (Fin n) F) (w : Fin k → F) :
    Finset (Projectivization F (Fin m → F) × Fin n) :=
  Finset.univ.filter fun pj ↦
    ∃ c : F, (fun u ↦ projExpandGenMatrix (fun r ↦ G * A r) u pj) = c • w

private lemma blockGriesmerBound_add_colSpanFinset_card_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    {G : Matrix (Fin k) (Fin n) F} (hG : LinearIndependent F G.row)
    {A : Fin m → Matrix (Fin n) (Fin n) F} (hA : IsTypeIGRC A)
    [Fintype (Projectivization F (Fin m → F))]
    {w : Fin k → F} (hw : w ≠ 0) :
    blockGriesmerBound (Fintype.card F) m (k - 1)
        (blockMinDist m n (typeIGRCCode G A : Set (Fin (m * n) → F))) +
      (colSpanFinset G A w).card ≤ n * projSum (Fintype.card F) m := by
  classical
  set S := colSpanFinset G A w; set U := LinearMap.ker (dotLinear w)
  let ψ : U →ₗ[F] (↥(Sᶜ) → F) :=
    { toFun := fun u x ↦ projExpandMap F m n (u.1 ᵥ* typeIGRCGenMatrix G A) x.1
      map_add' := fun u v ↦ by ext x; simp [Matrix.add_vecMul]
      map_smul' := fun a u ↦ by ext x; simp [Matrix.smul_vecMul] }
  have hvanish : ∀ (u : U) (pj : Projectivization F (Fin m → F) × Fin n),
      pj ∈ S → projExpandMap F m n (u.1 ᵥ* typeIGRCGenMatrix G A) pj = 0 := fun u pj hpj ↦ by
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hpj).2; have hu0 : u.1 ⬝ᵥ w = 0 := u.2
    rw [projExpandMap_vecMul_typeIGRCGenMatrix, hc, dotProduct_smul, hu0, smul_zero]
  have hwt : ∀ u : U, hammingNorm (ψ u) =
      Fintype.card F ^ (m - 1) * blockWeight m n (u.1 ᵥ* typeIGRCGenMatrix G A) := fun u ↦ by
    rw [← hammingNorm_projExpandMap m n (u.1 ᵥ* typeIGRCGenMatrix G A), hammingNorm, hammingNorm]
    refine Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun pj hpj ↦ ?_
    have hpj_ne := (Finset.mem_filter.mp hpj).2
    exact ⟨⟨pj, Finset.mem_compl.mpr fun hmS ↦ hpj_ne (hvanish u pj hmS)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj_ne⟩, rfl⟩
  have hinj_vec := vecMulLinear_typeIGRCGenMatrix_injective (by omega : 0 < m) hG hA
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]; intro u hu; have hw0 := hwt u; rw [hu, hammingNorm_zero] at hw0
    have hbw := (mul_eq_zero.mp hw0.symm).resolve_left
      (Nat.ne_of_gt (pow_pos Fintype.card_pos (m - 1)))
    rw [blockWeight_eq_zero_iff] at hbw; exact Subtype.ext (hinj_vec (by simpa using hbw))
  let D' : TauCeti.LinearCode F ↥(Sᶜ) := LinearMap.range ψ
  have hdim : Module.finrank F D' = k - 1 := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_ker_dotLinear hw]
  have hD'_ne : D' ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hD'_grp : D'.toAddSubgroup ≠ ⊥ := fun hbot ↦ hD'_ne <| eq_bot_iff.mpr fun y hy ↦ by
    have hm' : y ∈ D'.toAddSubgroup := hy; rwa [hbot, AddSubgroup.mem_bot] at hm'
  have hd_le : Fintype.card F ^ (m - 1) *
      blockMinDist m n (typeIGRCCode G A : Set (Fin (m * n) → F)) ≤
      (D' : Set (↥(Sᶜ) → F)).hammingMinDist := by
    refine (Set.le_hammingMinDist_iff_hammingNorm hD'_grp).mpr fun y hy hy0 ↦ ?_
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp (hy : y ∈ D')
    have hu_ne : u.1 ≠ 0 := fun h0 ↦ hy0 (by have hu0 : u = 0 := Subtype.ext h0; simp [hu0])
    rw [hwt u]; exact Nat.mul_le_mul_left _ (blockMinDist_le_blockWeight
      (mem_typeIGRCCode.mpr ⟨u.1, rfl⟩) (fun h0 ↦ hu_ne (hinj_vec (by simpa using h0))))
  have hg := (TauCeti.griesmerBound_mono_right hd_le (Fintype.card F) (k - 1)).trans
    (by simpa [hdim] using TauCeti.griesmerBound_le_card (C := D') hD'_ne)
  have hcardP := Nat.card_eq_fintype_card.symm.trans
    (projExpandCode_parameters_and_weightDistribution (C := typeIGRCCode G A)).1
  have hS_le := Finset.card_le_univ S
  rw [Fintype.card_prod, Fintype.card_fin] at hcardP hS_le
  rw [← blockGriesmerBound_eq_griesmerBound, hcardP] at hg; omega

/-- **Pigeonhole column-multiplicity Griesmer bound**: if `1 ≤ m`, `2 ≤ k`, `G.row` is linearly
independent, `IsTypeIGRC A`, and `μ₀ * projSum q k < n * projSum q m`, then
`blockGriesmerBound q m (k - 1) d_m + (μ₀ + 1) ≤ n * projSum q m`. -/
theorem typeIGRCCode_pigeonhole_griesmer
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n μ₀ : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    {G : Matrix (Fin k) (Fin n) F} (hG : LinearIndependent F G.row)
    {A : Fin m → Matrix (Fin n) (Fin n) F} (hA : IsTypeIGRC A)
    (hgt : μ₀ * projSum (Fintype.card F) k < n * projSum (Fintype.card F) m) :
    blockGriesmerBound (Fintype.card F) m (k - 1)
        (blockMinDist m n (typeIGRCCode G A : Set (Fin (m * n) → F))) + (μ₀ + 1) ≤
      n * projSum (Fintype.card F) m := by
  classical
  let _ : Fintype (Projectivization F (Fin m → F)) := Fintype.ofFinite _
  let _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
  have hcard_m := Nat.card_eq_fintype_card.symm.trans
    (projExpandCode_parameters_and_weightDistribution (C := typeIGRCCode G A)).1
  have hcard_k : Fintype.card (Projectivization F (Fin k → F)) = projSum (Fintype.card F) k := by
    rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank F (Fin k → F)
      (Module.finrank_fin_fun (R := F) (n := k)), Nat.card_eq_fintype_card, projSum_def]
  have he0 : (Pi.single ⟨0, by omega⟩ (1 : F) : Fin k → F) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h ⟨0, by omega⟩)
  let L₀ : Projectivization F (Fin k → F) := Projectivization.mk F _ he0
  have hcover : ∀ pj : Projectivization F (Fin m → F) × Fin n,
      1 ≤ (Finset.univ.filter fun L : Projectivization F (Fin k → F) ↦
        pj ∈ colSpanFinset G A L.rep).card := fun pj ↦ by
    set v := fun u : Fin k ↦ projExpandGenMatrix (fun r ↦ G * A r) u pj
    by_cases hv : v = 0
    · exact Finset.card_pos.mpr ⟨L₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by simp [v, hv]⟩⟩⟩
    · obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
      refine Finset.card_pos.mpr ⟨Projectivization.mk F v hv, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (a⁻¹ : Fˣ), ?_⟩⟩⟩
      have hrep : (Projectivization.mk F v hv).rep = (a : F) • v := by
        simpa [Units.smul_def] using ha.symm
      rw [hrep, smul_smul, Units.inv_mul, one_smul]
  have hsum_ge : n * projSum (Fintype.card F) m ≤
      ∑ L : Projectivization F (Fin k → F), (colSpanFinset G A L.rep).card := by
    calc n * projSum (Fintype.card F) m
        = ∑ _pj : Projectivization F (Fin m → F) × Fin n, (1 : ℕ) := by simp [hcard_m]
      _ ≤ ∑ pj : Projectivization F (Fin m → F) × Fin n,
            (Finset.univ.filter fun L : Projectivization F (Fin k → F) ↦
              pj ∈ colSpanFinset G A L.rep).card := Finset.sum_le_sum fun pj _ ↦ hcover pj
      _ = ∑ L : Projectivization F (Fin k → F),
            ∑ pj : Projectivization F (Fin m → F) × Fin n,
              if pj ∈ colSpanFinset G A L.rep then 1 else 0 := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ L : Projectivization F (Fin k → F), (colSpanFinset G A L.rep).card :=
          Finset.sum_congr rfl fun L _ ↦ by
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hex : ∃ L : Projectivization F (Fin k → F), μ₀ + 1 ≤ (colSpanFinset G A L.rep).card := by
    by_contra hall; push Not at hall
    have hsum_le : (∑ L : Projectivization F (Fin k → F), (colSpanFinset G A L.rep).card) ≤
        μ₀ * projSum (Fintype.card F) k :=
      (Finset.sum_le_sum fun L _ ↦ Nat.le_of_lt_succ (hall L)).trans_eq
        (by simp [hcard_k, mul_comm])
    omega
  obtain ⟨L, hL⟩ := hex
  have hbound := blockGriesmerBound_add_colSpanFinset_card_le hm hk hG hA L.rep_ne_zero; omega

private lemma blockGriesmerBound_add_blocks_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    {G : Matrix (Fin k) (Fin n) F} (hG : LinearIndependent F G.row)
    {A : Fin m → Matrix (Fin n) (Fin n) F} (hA : IsTypeIGRC A) :
    blockGriesmerBound (Fintype.card F) m (k - 1)
        (blockMinDist m n (typeIGRCCode G A : Set (Fin (m * n) → F))) + m ≤
      n * projSum (Fintype.card F) m := by
  classical
  let _ : Fintype (Projectivization F (Fin m → F)) := Fintype.ofFinite _
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (hG.ne_zero ⟨0, by omega⟩)
  let w : Fin k → F := fun u ↦ G u j₀
  have hw : w ≠ 0 := fun h0 ↦ hj₀ (congrFun h0 ⟨0, by omega⟩)
  let e : Fin m → Fin m → F := fun r r' ↦ if r' = r then 1 else 0
  have he : ∀ r : Fin m, e r ≠ 0 := fun r h0 ↦
    (one_ne_zero : (1 : F) ≠ 0) (by simpa [e] using congrFun h0 r)
  let p : Fin m → Projectivization F (Fin m → F) := fun r ↦ Projectivization.mk F (e r) (he r)
  have hperm := ((isTypeIGRC_def A).mp hA).2
  let σ : Fin m → Equiv.Perm (Fin n) := fun r ↦ Classical.choose ((isPermMatrix_def _).mp (hperm r))
  have hσ : ∀ r : Fin m, A r = (σ r).permMatrix F := fun r ↦
    Classical.choose_spec ((isPermMatrix_def (A r)).mp (hperm r))
  let f : Fin m → Projectivization F (Fin m → F) × Fin n := fun r ↦ (p r, σ r j₀)
  have hf_inj : Function.Injective f := fun r₁ r₂ h ↦ by
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F (e r₁) (e r₂) (he r₁) (he r₂)).mp
      (congrArg Prod.fst h)
    by_contra hne; have h1 := congrFun ha r₁
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, e, hne, ↓reduceIte, mul_zero] at h1
    exact (one_ne_zero : (1 : F) ≠ 0) h1.symm
  have hf_mem : ∀ r : Fin m, f r ∈ colSpanFinset G A w := fun r ↦ by
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (e r) (he r)
    have hrep : (p r).rep = (a : F) • e r := by simpa [p, Units.smul_def] using ha.symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (a : F), ?_⟩
    ext u; rw [projExpandGenMatrix_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_eq_single r]
    · have hGA : (G * A r) u (σ r j₀) = w u := by
        have hvec : (G * A r) u (σ r j₀) = (G.row u ᵥ* (σ r).permMatrix F) (σ r j₀) := by
          rw [hσ r]; rfl
        rw [hvec, Matrix.vecMul_permMatrix, Function.comp_apply, Equiv.symm_apply_apply]; rfl
      simp only [hrep, Pi.smul_apply, smul_eq_mul, e, ↓reduceIte, mul_one, hGA]
    · intro r' _ hr'
      simp only [hrep, Pi.smul_apply, smul_eq_mul, e, hr', ↓reduceIte, mul_zero, zero_mul]
    · exact fun h ↦ False.elim (h (Finset.mem_univ r))
  have hcard : m ≤ (colSpanFinset G A w).card := by
    have h1 := Finset.card_le_card (s := Finset.univ.image f) fun x hx ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; exact hf_mem r
    rwa [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at h1
  have hbound := blockGriesmerBound_add_colSpanFinset_card_le hm hk hG hA hw; omega

private lemma le_projSum_of_one_le {q : ℕ} (hq : 1 ≤ q) (m : ℕ) : m ≤ projSum q m := by
  rw [projSum_def]
  exact (by simp : m = ∑ _i ∈ Finset.range m, 1).trans_le
    (Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i q hq)

private lemma one_le_griesmerTopTerm_typeIGRCCode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    {G : Matrix (Fin k) (Fin n) F} (hG : LinearIndependent F G.row)
    {A : Fin m → Matrix (Fin n) (Fin n) F} (hA : IsTypeIGRC A) :
    1 ≤ (Fintype.card F ^ (m - 1) *
          blockMinDist m n (typeIGRCCode G A : Set (Fin (m * n) → F)) +
        Fintype.card F ^ (k - 1) - 1) / Fintype.card F ^ (k - 1) := by
  have hdim := finrank_typeIGRCCode (by omega : 0 < m) hG hA
  obtain ⟨c, _, hc0, hcw⟩ := exists_blockWeight_eq_blockMinDist (C := typeIGRCCode G A)
    (fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega)
  have hd_pos : 1 ≤ blockMinDist m n (typeIGRCCode G A : Set (Fin (m * n) → F)) := by
    rw [← hcw]; exact Nat.succ_le_of_lt ((blockWeight_pos_iff m n).mpr hc0)
  have hmul := Nat.mul_pos (Nat.one_le_pow (m - 1) _ (Fintype.card_pos (α := F))) hd_pos
  exact Nat.div_pos (by omega) (pow_pos Fintype.card_pos (k - 1))

/-- **Improved Griesmer bound for Type-I GRCs when `s < m`**: for a Type-I GRC of dimension
`k ≥ 2`, if `s = posMod t (projSum q m) < m` and either `t < m` or
`(t - s + m - 1) * projSum q k < n * projSum q m`, then
`blockGriesmerBound q m k d_m + m - s ≤ n * projSum q m`. -/
theorem typeIGRCCode_improved_griesmer_lt
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n : ℕ} (hk : 2 ≤ k)
    {G : Matrix (Fin k) (Fin n) F} (hG : LinearIndependent F G.row)
    {A : Fin m → Matrix (Fin n) (Fin n) F} (hA : IsTypeIGRC A) :
    let q := Fintype.card F
    let d_m := blockMinDist m n (typeIGRCCode G A : Set (Fin (m * n) → F))
    let t := (q ^ (m - 1) * d_m + q ^ (k - 1) - 1) / q ^ (k - 1)
    let s := posMod t (projSum q m)
    s < m → (t < m ∨ (t - s + m - 1) * projSum q k < n * projSum q m) →
      blockGriesmerBound q m k d_m + m - s ≤ n * projSum q m := by
  intro q d_m t s hs hcond
  have hs_pos : 1 ≤ s := posMod_pos t (projSum q m)
  have ht_pos : 1 ≤ t := one_le_griesmerTopTerm_typeIGRCCode (by omega) hk hG hA
  have hsucc := blockGriesmerBound_succ_right (by omega : 1 ≤ k) q m d_m
  rcases hcond with htm | hgt
  · have hmN : m ≤ projSum q m := le_projSum_of_one_le (Fintype.card_pos (α := F)) m
    have hst : s = t := posMod_eq_self ht_pos (by omega)
    have hbase := blockGriesmerBound_add_blocks_le (by omega) hk hG hA
    change blockGriesmerBound q m (k - 1) d_m + m ≤ n * projSum q m at hbase; omega
  · have hst : s ≤ t := posMod_le_self ht_pos (projSum q m)
    have hpig := typeIGRCCode_pigeonhole_griesmer (μ₀ := t - s + m - 1) (by omega) hk hG hA hgt
    change blockGriesmerBound q m (k - 1) d_m + (t - s + m - 1 + 1) ≤ n * projSum q m at hpig
    omega

/-- **Improved Griesmer bound for Type-I GRCs when `s = m`**: for a Type-I GRC of dimension
`k ≥ 2`, if `posMod t (projSum q m) = m` and
`((t - 1) / projSum q m * projSum q m + m) * projSum q k < n * projSum q m`, then
`blockGriesmerBound q m k d_m + 1 ≤ n * projSum q m`. -/
theorem typeIGRCCode_improved_griesmer_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n : ℕ} (hk : 2 ≤ k)
    {G : Matrix (Fin k) (Fin n) F} (hG : LinearIndependent F G.row)
    {A : Fin m → Matrix (Fin n) (Fin n) F} (hA : IsTypeIGRC A) :
    let q := Fintype.card F
    let d_m := blockMinDist m n (typeIGRCCode G A : Set (Fin (m * n) → F))
    let t := (q ^ (m - 1) * d_m + q ^ (k - 1) - 1) / q ^ (k - 1)
    let s := posMod t (projSum q m)
    s = m → ((t - 1) / projSum q m * projSum q m + m) * projSum q k < n * projSum q m →
      blockGriesmerBound q m k d_m + 1 ≤ n * projSum q m := by
  intro q d_m t s hs hgt
  have hs_pos : 1 ≤ s := posMod_pos t (projSum q m)
  have hm : 1 ≤ m := by omega
  have ht_pos : 1 ≤ t := one_le_griesmerTopTerm_typeIGRCCode hm hk hG hA
  have h0 := div_mul_add_posMod ht_pos (projSum q m)
  change (t - 1) / projSum q m * projSum q m + s = t at h0
  rw [show (t - 1) / projSum q m * projSum q m + m = t by omega] at hgt
  have hpig := typeIGRCCode_pigeonhole_griesmer (μ₀ := t) hm hk hG hA hgt
  change blockGriesmerBound q m (k - 1) d_m + (t + 1) ≤ n * projSum q m at hpig
  have hsucc := blockGriesmerBound_succ_right (by omega : 1 ≤ k) q m d_m; omega

private lemma zmod2_eq_ite_beq_local (x : ZMod 2) : x = if (x == 1) then 1 else 0 := by
  fin_cases x <;> rfl

private lemma zmod2_beq_one_eq_false_iff_local (x : ZMod 2) : (x == 1) = false ↔ x = 0 := by
  revert x; decide

private lemma forall_fin2_ne_zero_zmod2_local {P : (Fin 2 → ZMod 2) → Prop}
    (h : ∀ b₀ b₁ : Bool, (b₀ || b₁) = true →
      P (fun i ↦ if i.1 = 0 then (if b₀ then 1 else 0) else (if b₁ then 1 else 0))) :
    ∀ u : Fin 2 → ZMod 2, u ≠ 0 → P u := fun u hu ↦ by
  have heq : u = fun i ↦
      if i.1 = 0 then (if u 0 == 1 then 1 else 0) else (if u 1 == 1 then 1 else 0) := by
    ext i; fin_cases i <;> exact zmod2_eq_ite_beq_local _
  rw [heq]; refine h (u 0 == 1) (u 1 == 1) ?_
  by_contra hfalse; simp only [Bool.not_eq_true, Bool.or_eq_false_iff,
    zmod2_beq_one_eq_false_iff_local] at hfalse
  exact hu (by ext i; fin_cases i <;> simp [hfalse.1, hfalse.2])

private lemma linearIndependent_fin2_matrix {R : Type*} [Ring R] {m n : ℕ}
    (M : Fin 2 → Matrix (Fin m) (Fin n) R) (i j₀ : Fin m × Fin n)
    (h0 : M 0 i.1 i.2 = 1 ∧ M 1 i.1 i.2 = 0) (h1 : M 0 j₀.1 j₀.2 = 0 ∧ M 1 j₀.1 j₀.2 = 1) :
    LinearIndependent R M := by
  rw [Fintype.linearIndependent_iff]; intro g hg k
  have hg0 : g 0 = 0 := by
    have h := congrFun (congrFun hg i.1) i.2
    rw [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, h0.1, h0.2] at h
    simpa using h
  have hg1 : g 1 = 0 := by
    have h := congrFun (congrFun hg j₀.1) j₀.2
    rw [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, h1.1, h1.2] at h
    simpa using h
  fin_cases k
  · exact hg0
  · exact hg1

private lemma linearIndependent_fin2_row {R : Type*} [Ring R] {n : ℕ}
    (G : Matrix (Fin 2) (Fin n) R) (j₀ j₁ : Fin n)
    (h0 : G 0 j₀ = 1 ∧ G 1 j₀ = 0) (h1 : G 0 j₁ = 0 ∧ G 1 j₁ = 1) :
    LinearIndependent R G.row := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have hg0 : g 0 = 0 := by
    have h := congrFun hg j₀; rw [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.smul_apply] at h
    simpa [Matrix.row_apply, h0.1, h0.2] using h
  have hg1 : g 1 = 0 := by
    have h := congrFun hg j₁; rw [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.smul_apply] at h
    simpa [Matrix.row_apply, h1.1, h1.2] using h
  fin_cases i
  · exact hg0
  · exact hg1

private abbrev permSeq2 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Fin 2 → Matrix (Fin n) (Fin n) (ZMod 2) := fun r ↦ ((σ ^ r.1)⁻¹).permMatrix (ZMod 2)

private abbrev permSeq2Ite {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Fin 2 → Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun r ↦ if r.1 = 0 then 1 else σ⁻¹.permMatrix (ZMod 2)

private lemma permSeq2_eq_ite {n : ℕ} (σ : Equiv.Perm (Fin n)) : permSeq2 σ = permSeq2Ite σ := by
  ext r i j; fin_cases r <;> simp [permSeq2, permSeq2Ite, Matrix.one_apply]

private lemma regular2BlockZMod2_props {n : ℕ} (G : Matrix (Fin 2) (Fin n) (ZMod 2))
    (σ : Equiv.Perm (Fin n)) (d : ℕ) (hG : LinearIndependent (ZMod 2) G.row)
    (h0 : (typeIGRCGenMatrix G (permSeq2Ite σ)).row 0 ≠ 0)
    (hd1 : blockWeight 2 n ((typeIGRCGenMatrix G (permSeq2Ite σ)).row 0) = d)
    (hd2 : ∀ b₀ b₁ : Bool, (b₀ || b₁) = true → d ≤ blockWeight 2 n
      ((fun i : Fin 2 ↦ if i.1 = 0 then (if b₀ then 1 else 0) else (if b₁ then 1 else 0)) ᵥ*
        typeIGRCGenMatrix G (permSeq2Ite σ))) :
    IsTypeIGRC (permSeq2 σ) ∧ IsRegularTypeIGRC (permSeq2 σ) ∧
      Module.finrank (ZMod 2) (typeIGRCCode G (permSeq2 σ)) = 2 ∧
      blockMinDist 2 n (typeIGRCCode G (permSeq2 σ) : Set (Fin (2 * n) → ZMod 2)) = d := by
  have hreg : IsRegularTypeIGRC (permSeq2 σ) := isRegularTypeIGRC_permMatrix σ 2
  have htype : IsTypeIGRC (permSeq2 σ) := ((isRegularTypeIGRC_def _).mp hreg).1
  have hdim := finrank_typeIGRCCode (by decide : 0 < 2) hG htype
  refine ⟨htype, hreg, hdim, ?_⟩; rw [typeIGRCCode_def, permSeq2_eq_ite σ]
  have hne : (typeIGRCGenMatrix G (permSeq2Ite σ)).generatedBy ≠ ⊥ := by
    rw [← permSeq2_eq_ite σ, ← typeIGRCCode_def]; intro hbot; rw [hbot, finrank_bot] at hdim; omega
  refine le_antisymm (((le_blockMinDist_iff_blockWeight hne).mp le_rfl _
    (Matrix.row_mem_generatedBy _ 0) h0).trans_eq hd1)
    ((le_blockMinDist_iff_blockWeight hne).mpr fun w hw hw0 ↦ ?_)
  obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp hw
  exact forall_fin2_ne_zero_zmod2_local
    (P := fun u ↦ d ≤ blockWeight 2 n (u ᵥ* typeIGRCGenMatrix G (permSeq2Ite σ)))
    hd2 u (fun h ↦ hw0 (by simp [h]))

/-- **Genuine-carrier counterexample** refuting the unguarded multi-wrap (`ε ≥ 1`) pigeonhole claim
when `(t - s + m - 1) * projSum q k < n * projSum q m` is omitted: a regular, non-degenerate,
full-length $[(4, 2), 2, 4]_2$ Type-I GRC over `ZMod 2` with `s = 1 < 2` and
`4 * projSum 2 2 = 12 < 13 = blockGriesmerBound 2 2 2 4 + 2 - s`. -/
theorem counterexample_theorem1_part1_eps_pos :
    ∃ (G : Matrix (Fin 2) (Fin 4) (ZMod 2)) (A : Fin 2 → Matrix (Fin 4) (Fin 4) (ZMod 2)),
      IsTypeIGRC A ∧ IsRegularTypeIGRC A ∧ IsNonDegenerateTypeIGRC A ∧
        LinearIndependent (ZMod 2) G.row ∧ IsFullLength (G.generatedBy : Set (Fin 4 → ZMod 2)) ∧
        Module.finrank (ZMod 2) (typeIGRCCode G A) = 2 ∧
        blockMinDist 2 4 (typeIGRCCode G A : Set (Fin (2 * 4) → ZMod 2)) = 4 ∧
        let q := Fintype.card (ZMod 2)
        let d_m := blockMinDist 2 4 (typeIGRCCode G A : Set (Fin (2 * 4) → ZMod 2))
        let t := (q ^ (2 - 1) * d_m + q ^ (2 - 1) - 1) / q ^ (2 - 1)
        let s := posMod t (projSum q 2)
        s < 2 ∧ 4 * projSum q 2 < blockGriesmerBound q 2 2 d_m + 2 - s := by
  let G : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
    Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 < 2) ∨ (i.1 = 1 ∧ 2 ≤ j.1) then 1 else 0
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hG_li := linearIndependent_fin2_row G 0 2 (by decide) (by decide)
  have hnd : IsNonDegenerateTypeIGRC (permSeq2 σ) := by
    rw [isNonDegenerateTypeIGRC_def, permSeq2_eq_ite σ]
    exact linearIndependent_fin2_matrix _ (0, 0) (0, 2) (by decide) (by decide)
  have hfull : IsFullLength (G.generatedBy : Set (Fin 4 → ZMod 2)) :=
    (isFullLength_iff _).mpr fun j ↦ by
      fin_cases j <;> first
        | exact ⟨G.row 0, Matrix.row_mem_generatedBy G 0, by decide⟩
        | exact ⟨G.row 1, Matrix.row_mem_generatedBy G 1, by decide⟩
  obtain ⟨htype, hreg, hdim, hdist⟩ := regular2BlockZMod2_props G σ 4 hG_li
    (fun h ↦ absurd (congrFun h 0) (by decide)) (by decide)
    (fun b₀ b₁ hb ↦ by cases b₀ <;> cases b₁ <;> first | contradiction | decide)
  refine ⟨G, permSeq2 σ, htype, hreg, hnd, hG_li, hfull, hdim, hdist, ?_⟩
  dsimp +zetaHave only; rw [hdist, ZMod.card 2]; decide

/-- **Genuine-carrier counterexample** refuting the unguarded `s = m` and `m * n* > N_k` claim when
`((t - 1) / projSum q m * projSum q m + m) * projSum q k < n * projSum q m` is omitted: a regular,
non-degenerate, full-length $[(2, 2), 2, 2]_2$ Type-I GRC over `ZMod 2` with `s = 2`, `2 * n* > 3`,
and `2 * projSum 2 2 = 6 < 7 = blockGriesmerBound 2 2 2 2 + 1`. -/
theorem counterexample_theorem1_part2_eps_zero :
    ∃ (G : Matrix (Fin 2) (Fin 2) (ZMod 2)) (A : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2)),
      IsTypeIGRC A ∧ IsRegularTypeIGRC A ∧ IsNonDegenerateTypeIGRC A ∧
        LinearIndependent (ZMod 2) G.row ∧ IsFullLength (G.generatedBy : Set (Fin 2 → ZMod 2)) ∧
        Module.finrank (ZMod 2) (typeIGRCCode G A) = 2 ∧
        blockMinDist 2 2 (typeIGRCCode G A : Set (Fin (2 * 2) → ZMod 2)) = 2 ∧
        let q := Fintype.card (ZMod 2)
        let d_m := blockMinDist 2 2 (typeIGRCCode G A : Set (Fin (2 * 2) → ZMod 2))
        let t := (q ^ (2 - 1) * d_m + q ^ (2 - 1) - 1) / q ^ (2 - 1)
        let s := posMod t (projSum q 2)
        let n_star := posMod 2 (projSum q 2)
        s = 2 ∧ projSum q 2 < 2 * n_star ∧ projSum q 2 < 2 * (2 % projSum q 2) ∧
          2 * projSum q 2 < blockGriesmerBound q 2 2 d_m + 1 := by
  let G : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hG_li := linearIndependent_fin2_row G 0 1 (by decide) (by decide)
  have hnd : IsNonDegenerateTypeIGRC (permSeq2 σ) := by
    rw [isNonDegenerateTypeIGRC_def, permSeq2_eq_ite σ]
    exact linearIndependent_fin2_matrix _ (0, 0) (0, 1) (by decide) (by decide)
  have hfull : IsFullLength (G.generatedBy : Set (Fin 2 → ZMod 2)) :=
    (isFullLength_iff _).mpr fun j ↦ by
      fin_cases j <;> first
        | exact ⟨G.row 0, Matrix.row_mem_generatedBy G 0, by decide⟩
        | exact ⟨G.row 1, Matrix.row_mem_generatedBy G 1, by decide⟩
  obtain ⟨htype, hreg, hdim, hdist⟩ := regular2BlockZMod2_props G σ 2 hG_li
    (fun h ↦ absurd (congrFun h 0) (by decide)) (by decide)
    (fun b₀ b₁ hb ↦ by cases b₀ <;> cases b₁ <;> first | contradiction | decide)
  refine ⟨G, permSeq2 σ, htype, hreg, hnd, hG_li, hfull, hdim, hdist, ?_⟩
  dsimp +zetaHave only; rw [hdist, ZMod.card 2]; decide

private lemma mul_div_add_sub_one_eq {q m : ℕ} (hq : 1 ≤ q) : (q * m + q - 1) / q = m := by
  have h : q * m + q - 1 = (q - 1) + m * q := by rw [mul_comm]; omega
  rw [h, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (by omega), zero_add]

private lemma blockGriesmerBound_example2_eq {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) :
    blockGriesmerBound q 2 (k + 2) (q ^ k - q ^ (k - 2)) = q ^ k * projSum q 2 := by
  have hproj : projSum q 2 = 1 + q := by simp [projSum_succ, projSum_zero]
  have hsq : 4 ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul hq hq
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; induction d with
  | zero =>
    simp only [Nat.add_zero, Nat.sub_self, pow_zero]
    have h1 : (q ^ 2 - 1 + q - 1) / q = q := by
      rw [show q ^ 2 - 1 + q - 1 = (q - 2) + q * q by rw [← sq]; omega,
        Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    have h2 : (q + q - 1) / q = 1 := by
      rw [show q + q - 1 = (q - 1) + 1 * q by omega, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt (by omega), zero_add]
    rw [blockGriesmerBound_succ (by omega), show 2 - 1 = 1 from rfl, pow_one,
      mul_div_add_sub_one_eq (by omega), TauCeti.griesmerBound_succ (by omega), h1,
      TauCeti.griesmerBound_succ (by omega), h2, TauCeti.griesmerBound_one_middle, hproj]
    have hq3 : q ≤ q * q ^ 2 := Nat.le_mul_of_pos_right q (by omega)
    rw [Nat.mul_sub, mul_one, show q ^ 2 * (1 + q) = q ^ 2 + q * q ^ 2 by ring]; omega
  | succ d ih =>
    set m₀ := 2 + d; have hm₀ : 2 ≤ m₀ := Nat.le_add_right 2 d
    have hpow : q ^ (m₀ + 1) - q ^ (m₀ - 1) = q * (q ^ m₀ - q ^ (m₀ - 2)) := by
      rw [Nat.mul_sub, pow_succ', show m₀ - 1 = (m₀ - 2) + 1 by omega, pow_succ']
    have hq2_pow : q ^ 2 * q ^ (m₀ - 2) = q ^ m₀ := by rw [← pow_add]; congr 1; omega
    have hbg : TauCeti.griesmerBound q (m₀ + 2) (q * (q ^ m₀ - q ^ (m₀ - 2))) =
        blockGriesmerBound q 2 (m₀ + 2) (q ^ m₀ - q ^ (m₀ - 2)) := by
      rw [blockGriesmerBound_eq_griesmerBound, show 2 - 1 = 1 from rfl, pow_one]
    rw [show 2 + (d + 1) = m₀ + 1 by omega, show m₀ + 1 - 2 = m₀ - 1 by omega, hpow,
      blockGriesmerBound_succ (by omega), show 2 - 1 = 1 from rfl, pow_one,
      mul_div_add_sub_one_eq (by omega), hbg, ih hm₀, hproj, pow_succ']
    have h1_pow : 1 ≤ q ^ m₀ := Nat.one_le_pow m₀ q (by omega)
    have hq2_le : q ^ m₀ ≤ q ^ 2 * q ^ m₀ := by
      have h1m := Nat.mul_le_mul_right (q ^ m₀) (by omega : 1 ≤ q ^ 2); omega
    have hmul : q * (q * (q ^ m₀ - q ^ (m₀ - 2))) = q ^ 2 * q ^ m₀ - q ^ m₀ := by
      rw [show q * (q * (q ^ m₀ - q ^ (m₀ - 2))) = q ^ 2 * (q ^ m₀ - q ^ (m₀ - 2)) by ring,
        Nat.mul_sub, hq2_pow]
    rw [hmul, show q ^ m₀ * (1 + q) = q ^ m₀ + q * q ^ m₀ by ring,
      show q * q ^ m₀ * (1 + q) = q * q ^ m₀ + q ^ 2 * q ^ m₀ by ring]; omega

private lemma div_pred_eq_of_mul {q M : ℕ} (hq : 2 ≤ q) (hM : 1 ≤ M) :
    (M * q - 1 + q - 1) / q = (M * q + q - 1) / q := by
  have hle : q ≤ M * q := Nat.le_mul_of_pos_left q hM
  rw [show M * q - 1 + q - 1 = (q - 2) + M * q by omega,
    show M * q + q - 1 = (q - 1) + M * q by omega, Nat.add_mul_div_right _ _ (by omega),
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

private lemma blockGriesmerBound_example2_pred {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) :
    blockGriesmerBound q 2 (k + 2) (q ^ k - q ^ (k - 2) - 1) ≤ (q ^ k - 1) * projSum q 2 ∧
      ((2 < q ∨ 3 ≤ k) → blockGriesmerBound q 2 (k + 2) (q ^ k - q ^ (k - 2) - 1) =
        (q ^ k - 1) * projSum q 2) := by
  have hproj : projSum q 2 = 1 + q := by simp [projSum_succ, projSum_zero]
  set d₂ := q ^ k - q ^ (k - 2)
  have hpow : q ^ 2 * q ^ (k - 2) = q ^ k := by rw [← pow_add]; congr 1; omega
  have hpos_pow : 1 ≤ q ^ (k - 2) := Nat.one_le_pow (k - 2) q (by omega)
  have hsq : 4 ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul hq hq
  have hd₂ : 3 ≤ d₂ := by
    have hsub : d₂ = (q ^ 2 - 1) * q ^ (k - 2) := by dsimp [d₂]; rw [Nat.sub_mul, one_mul, hpow]
    have hmul3 := Nat.mul_le_mul (by omega : 3 ≤ q ^ 2 - 1) hpos_pow; omega
  have heq₂ := blockGriesmerBound_example2_eq hq hk
  change blockGriesmerBound q 2 (k + 2) d₂ = q ^ k * projSum q 2 at heq₂
  have hexp₁ : blockGriesmerBound q 2 (k + 2) (d₂ - 1) =
      q * (d₂ - 1) + ((d₂ - 1) + TauCeti.griesmerBound q k ((d₂ - 1 + q - 1) / q)) := by
    rw [blockGriesmerBound_succ (by omega), pow_one, mul_div_add_sub_one_eq (by omega),
      TauCeti.griesmerBound_succ (by omega)]
  have hexp₂ : blockGriesmerBound q 2 (k + 2) d₂ =
      q * d₂ + (d₂ + TauCeti.griesmerBound q k ((d₂ + q - 1) / q)) := by
    rw [blockGriesmerBound_succ (by omega), pow_one, mul_div_add_sub_one_eq (by omega),
      TauCeti.griesmerBound_succ (by omega)]
  have hmono := TauCeti.griesmerBound_mono_right
    (Nat.div_le_div_right (by omega) : (d₂ - 1 + q - 1) / q ≤ (d₂ + q - 1) / q) q k
  have hrhs : (q ^ k - 1) * projSum q 2 + (q + 1) = q ^ k * projSum q 2 := by
    have hle_p := Nat.mul_le_mul_right (projSum q 2) (Nat.one_le_pow k q (by omega))
    rw [Nat.sub_mul, one_mul]; rw [hproj] at hle_p ⊢; omega
  have hqd₂ : q * (d₂ - 1) + q = q * d₂ := by
    have hle_q := Nat.le_mul_of_pos_right q (by omega : 0 < d₂); rw [Nat.mul_sub, mul_one]; omega
  refine ⟨by omega, fun hcond ↦ ?_⟩
  have hdiv_eq : (d₂ - 1 + q - 1) / q = (d₂ + q - 1) / q := by
    rcases eq_or_lt_of_le hk with rfl | hk3
    · have hq3 : 2 < q := hcond.resolve_right (by omega)
      rw [show d₂ = q ^ 2 - 1 by simp [d₂],
        show q ^ 2 - 1 - 1 + q - 1 = (q - 3) + q * q by rw [← sq]; omega,
        show q ^ 2 - 1 + q - 1 = (q - 2) + q * q by rw [← sq]; omega,
        Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
    · have hm : d₂ = (q ^ (k - 1) - q ^ (k - 3)) * q := by
        dsimp [d₂]; rw [Nat.sub_mul, ← pow_succ, ← pow_succ,
          show (k - 1) + 1 = k by omega, show (k - 3) + 1 = k - 2 by omega]
      have hlt : q ^ (k - 3) < q ^ (k - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [hm]; exact div_pred_eq_of_mul hq (by omega)
  rw [hdiv_eq] at hexp₁; omega

/-- **Non-existence of $2$-block Type-I GRCs at $b$-symbol Griesmer parameters**: for any finite
field `F` of cardinality `q` and `k ≥ 2`, both `[(q ^ k - 1, 2), k + 2, q ^ k - q ^ (k - 2) - 1]_q`
and `[(q ^ k, 2), k + 2, q ^ k - q ^ (k - 2)]_q` satisfy the block Griesmer bound yet admit no
Type-I GRC over `F`. -/
theorem example2_nonexistence_typeIGRC
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ} (hk : 2 ≤ k) :
    let q := Fintype.card F
    let d₁ := q ^ k - q ^ (k - 2) - 1
    let d₂ := q ^ k - q ^ (k - 2)
    blockGriesmerBound q 2 (k + 2) d₁ ≤ (q ^ k - 1) * projSum q 2 ∧
      blockGriesmerBound q 2 (k + 2) d₂ ≤ q ^ k * projSum q 2 ∧
      (¬ ∃ (G : Matrix (Fin (k + 2)) (Fin (q ^ k - 1)) F)
          (A : Fin 2 → Matrix (Fin (q ^ k - 1)) (Fin (q ^ k - 1)) F),
          IsTypeIGRC A ∧ LinearIndependent F G.row ∧
            blockMinDist 2 (q ^ k - 1)
              (typeIGRCCode G A : Set (Fin (2 * (q ^ k - 1)) → F)) = d₁) ∧
      (¬ ∃ (G : Matrix (Fin (k + 2)) (Fin (q ^ k)) F)
          (A : Fin 2 → Matrix (Fin (q ^ k)) (Fin (q ^ k)) F),
          IsTypeIGRC A ∧ LinearIndependent F G.row ∧
            blockMinDist 2 (q ^ k)
              (typeIGRCCode G A : Set (Fin (2 * q ^ k) → F)) = d₂) := by
  intro q d₁ d₂; have hq : 2 ≤ q := Fintype.one_lt_card
  have hgb₁ := blockGriesmerBound_example2_pred hq hk
  have hgb₂ := blockGriesmerBound_example2_eq hq hk
  have hpow : q ^ 2 * q ^ (k - 2) = q ^ k := by rw [← pow_add]; congr 1; omega
  have hpos_pow : 1 ≤ q ^ (k - 2) := Nat.one_le_pow (k - 2) q (by omega)
  have hsq : 4 ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul hq hq
  have hd₁_pos : 2 ≤ d₁ := by
    have hsub : d₂ = (q ^ 2 - 1) * q ^ (k - 2) := by dsimp [d₂]; rw [Nat.sub_mul, one_mul, hpow]
    have hmul3 := Nat.mul_le_mul (by omega : 3 ≤ q ^ 2 - 1) hpos_pow
    change 2 ≤ d₂ - 1; omega
  have ht_eq : ∀ d : ℕ, 1 ≤ d → d ≤ d₂ →
      (q ^ (2 - 1) * d + q ^ (k + 2 - 1) - 1) / q ^ (k + 2 - 1) = 1 := fun d hd_pos hd_le ↦ by
    have hqd_pos : 1 ≤ q * d := Nat.mul_pos (by omega) hd_pos
    have hqd_lt : q * d < q ^ (k + 1) := by
      have h1 : q * d ≤ q * d₂ := Nat.mul_le_mul_left q hd_le
      have h2 : q * d₂ = q ^ (k + 1) - q ^ (k - 1) := by
        dsimp [d₂]; rw [Nat.mul_sub, ← pow_succ', ← pow_succ', show (k - 2) + 1 = k - 1 by omega]
      have hpos_k1 : 1 ≤ q ^ (k - 1) := Nat.one_le_pow (k - 1) q (by omega)
      have hle_k1 : q ^ (k - 1) ≤ q ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [show 2 - 1 = 1 from rfl, pow_one, show k + 2 - 1 = k + 1 by omega,
      show q * d + q ^ (k + 1) - 1 = (q * d - 1) + 1 * q ^ (k + 1) by omega,
      Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero (by positivity)),
      Nat.div_eq_of_lt (by omega), zero_add]
  have hno : ∀ {n₀ d₀ : ℕ}, 1 ≤ d₀ → d₀ ≤ d₂ →
      blockGriesmerBound q 2 (k + 2) d₀ = n₀ * projSum q 2 →
      ¬ ∃ (G : Matrix (Fin (k + 2)) (Fin n₀) F) (A : Fin 2 → Matrix (Fin n₀) (Fin n₀) F),
        IsTypeIGRC A ∧ LinearIndependent F G.row ∧
          blockMinDist 2 n₀ (typeIGRCCode G A : Set (Fin (2 * n₀) → F)) = d₀ := by
    rintro n₀ d₀ hd₀_pos hd₀_le hgb ⟨G, A, hA, hG, hdist⟩
    have hbd := typeIGRCCode_improved_griesmer_lt (by omega : 2 ≤ k + 2) hG hA
    dsimp +zetaHave only at hbd
    have hs₁ : posMod 1 (projSum q 2) = 1 :=
      posMod_eq_self le_rfl (by have := le_projSum_of_one_le (by omega : 1 ≤ q) 2; omega)
    rw [show Fintype.card F = q from rfl, hdist, ht_eq d₀ hd₀_pos hd₀_le, hs₁] at hbd
    have himp := hbd (by omega) (Or.inl (by omega)); omega
  refine ⟨hgb₁.1, hgb₂.le, ?_, hno (by change 2 ≤ d₂ - 1 at hd₁_pos; omega) le_rfl hgb₂⟩
  by_cases hqk22 : q = 2 ∧ k = 2
  · rintro ⟨G, _, _, hG, _⟩
    have hkn : k + 2 ≤ q ^ k - 1 := by
      simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hG.fintype_card_le_finrank
    rw [hqk22.1, hqk22.2] at hkn; omega
  · exact hno (by omega) (by dsimp [d₁, d₂]; omega) (hgb₁.2 (by omega))

end ImprovedGriesmerTypeI

/-! ### 3. Maximum cycle length and SBDH Singleton bound for regular Type-I GRCs (Theorem 2) -/

section RegularTypeISingletonBound

/-- Maximum cycle (orbit) length $\jmath$ of `σ : Equiv.Perm (Fin n)` (`0` when `n = 0`). -/
noncomputable def maxCycleLen {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ : Finset (Fin n)).sup fun i ↦ Function.minimalPeriod σ i

/-- Definitional expansion of `maxCycleLen`. -/
theorem maxCycleLen_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    maxCycleLen σ = (Finset.univ : Finset (Fin n)).sup fun i ↦ Function.minimalPeriod σ i := by
  rfl

/-- `maxCycleLen σ` equals the supremum of `⟨σ⟩`-orbit cardinalities across `Fin n`. -/
theorem maxCycleLen_eq_sup_orbit_ncard {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    maxCycleLen σ =
      (Finset.univ : Finset (Fin n)).sup fun i ↦
        (MulAction.orbit (Subgroup.zpowers σ) i).ncard := by
  rw [maxCycleLen_def]; refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [← Equiv.Perm.ncard_setOf_sameCycle (σ := σ) i]
  congr 1; ext y; exact Equiv.Perm.sameCycle_iff_mem_orbit_zpowers σ

/-- The maximum cycle length of `σ : Equiv.Perm (Fin n)` is at most `n`. -/
theorem maxCycleLen_le {n : ℕ} (σ : Equiv.Perm (Fin n)) : maxCycleLen σ ≤ n := by
  rw [maxCycleLen_def]; refine Finset.sup_le fun i _ ↦ ?_
  rw [← Equiv.Perm.ncard_setOf_sameCycle (σ := σ) i]
  exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp)

/-- For `1 ≤ n`, the full cyclic shift `TauCeti.cyclicShiftPerm n` has `maxCycleLen = n`. -/
theorem maxCycleLen_cyclicShiftPerm {n : ℕ} (hn : 1 ≤ n) :
    maxCycleLen (TauCeti.cyclicShiftPerm n) = n := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hpow : ∀ (t : ℕ) (i : Fin n), ((TauCeti.cyclicShiftPerm n ^ t) i).1 = (i.1 + t) % n := by
    intro t; induction t with
    | zero => intro i; simp [Nat.mod_eq_of_lt i.2]
    | succ t ih =>
      intro i; rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih i,
        Nat.mod_add_mod, Nat.add_assoc]
  let i₀ : Fin n := ⟨0, hn⟩
  have hsc : ∀ y : Fin n, (TauCeti.cyclicShiftPerm n).SameCycle i₀ y := fun y ↦ ⟨(y.1 : ℤ), by
    rw [zpow_natCast]; exact Fin.ext (by rw [hpow y.1 i₀, Nat.zero_add, Nat.mod_eq_of_lt y.2])⟩
  have hper : Function.minimalPeriod (TauCeti.cyclicShiftPerm n) i₀ = n := by
    simpa using Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle
      (σ := TauCeti.cyclicShiftPerm n) hsc i₀
  refine le_antisymm (maxCycleLen_le _) ?_; rw [maxCycleLen_def]
  exact hper.symm.le.trans (Finset.le_sup
    (f := fun i ↦ Function.minimalPeriod (TauCeti.cyclicShiftPerm n) i) (Finset.mem_univ i₀))

private lemma perm_pow_mod_minimalPeriod {α : Type*} (σ : Equiv.Perm α) (x : α) (a : ℕ) :
    (σ ^ a) x = (σ ^ (a % Function.minimalPeriod σ x)) x := by
  set j := Function.minimalPeriod σ x
  have hfix : (σ ^ j) x = x :=
    (congrFun (Equiv.Perm.coe_pow σ j) x).trans Function.iterate_minimalPeriod
  have hmul : ∀ q : ℕ, (σ ^ (j * q)) x = x := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, hfix]
  conv_lhs => rw [← Nat.div_add_mod a j, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]

private lemma orbit_fin_injective {α : Type*} (σ : Equiv.Perm α) (x : α) :
    Function.Injective (fun t : Fin (Function.minimalPeriod σ x) ↦ (σ ^ t.1) x) := by
  set j := Function.minimalPeriod σ x
  have hlt_ne : ∀ a b : ℕ, a < b → b < j → (σ ^ a) x ≠ (σ ^ b) x := fun a b hab hbj heq ↦ by
    have hper : Function.IsPeriodicPt σ (b - a) x := by
      change (⇑σ)^[b - a] x = x; rw [← Equiv.Perm.coe_pow]
      have h1 : (σ ^ b) x = (σ ^ a) ((σ ^ (b - a)) x) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le]
      exact (σ ^ a).injective (h1.symm.trans heq.symm)
    have hle := hper.minimalPeriod_le (by omega); omega
  intro t₁ t₂ h; rcases lt_trichotomy t₁.1 t₂.1 with hlt | heq | hgt
  · exact False.elim (hlt_ne t₁.1 t₂.1 hlt t₂.2 h)
  · exact Fin.ext heq
  · exact False.elim (hlt_ne t₂.1 t₁.1 hgt t₁.2 h.symm)

/-- **SBDH Singleton upper bound for regular Type-I GRCs**: for any linear code
`C : TauCeti.LinearCode F (Fin n)`, permutation `σ : Equiv.Perm (Fin n)` with
`Module.finrank F C ≤ maxCycleLen σ`, and `1 ≤ r ≤ m ≤ Module.finrank F C`,
`subBlockMinDist (regularTypeIGRC C σ m) r ≤ n - Module.finrank F C + r`. -/
theorem subBlockMinDist_regularTypeIGRC_le {F : Type*} [Field F] [DecidableEq F] {m n r : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} {σ : Equiv.Perm (Fin n)} (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (hmk : m ≤ Module.finrank F C) (hkσ : Module.finrank F C ≤ maxCycleLen σ) :
    subBlockMinDist (regularTypeIGRC C σ m) r ≤ n - Module.finrank F C + r := by
  set k := Module.finrank F C; set j := maxCycleLen σ
  have hj_pos : 1 ≤ j := by omega
  have hrj : r ≤ j := by omega
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hj0 : j = 0 := by simp [j, maxCycleLen_def, hemp]
    omega
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n)) hne_univ
    (fun i ↦ Function.minimalPeriod σ i)
  have hj_eq : Function.minimalPeriod σ i₀ = j := hi₀.symm
  let orb : Fin j → Fin n := fun t ↦ (σ ^ t.1) i₀
  have horb_inj : Function.Injective orb := fun t₁ t₂ h ↦
    Fin.ext (congrArg (fun x : Fin (Function.minimalPeriod σ i₀) ↦ x.1)
      (@orbit_fin_injective _ σ i₀ ⟨t₁.1, hj_eq.symm ▸ t₁.2⟩ ⟨t₂.1, hj_eq.symm ▸ t₂.2⟩ h))
  have horb_mod : ∀ a : ℕ, (σ ^ a) i₀ = orb ⟨a % j, Nat.mod_lt a hj_pos⟩ := fun a ↦ by
    simpa [orb, hj_eq] using perm_pow_mod_minimalPeriod σ i₀ a
  let O : Finset (Fin n) := Finset.univ.image orb
  have hO_card : O.card = j := by
    rw [Finset.card_image_of_injective _ horb_inj, Finset.card_univ, Fintype.card_fin]
  have hOc_card : Oᶜ.card = n - j := by rw [Finset.card_compl, Fintype.card_fin, hO_card]
  have hjn : j ≤ n := by have h := Finset.card_le_univ O; rwa [Fintype.card_fin, hO_card] at h
  let T : Finset (Fin m) := Finset.univ.image (Fin.castLE hrm)
  have hT_card : T.card = r := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hrm), Finset.card_univ,
      Fintype.card_fin]
  let fT : Fin T.card → Fin m := fun s ↦ ⟨s.1, by omega⟩
  have hfT_eq : fT = ⇑(T.orderEmbOfFin rfl) := Finset.orderEmbOfFin_unique rfl
    (fun s ↦ Finset.mem_image.mpr ⟨⟨s.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ hab ↦ hab)
  have hemb_val : ∀ s : Fin T.card, (T.orderEmbOfFin rfl s).1 = s.1 := fun s ↦ by rw [← hfT_eq]
  let projWord : (Fin n → F) → (Fin (T.card * n) → F) := fun c idx ↦
    let p := finProdFinEquiv.symm idx; c ((σ ^ p.1.1) p.2)
  have hproj_apply : ∀ (c : Fin n → F) (s : Fin T.card) (i : Fin n),
      projWord c (finProdFinEquiv (s, i)) = c ((σ ^ s.1) i) := fun c s i ↦ by
    dsimp only [projWord]; rw [Equiv.symm_apply_apply]
  have hproj_mem : ∀ c ∈ C, projWord c ∈ subBlockCodeFinset (regularTypeIGRC C σ m) T :=
    fun c hc ↦ mem_subBlockCodeFinset.mpr ⟨regularTypeIGRCMap F σ m c,
      by rw [regularTypeIGRC_def]; exact Submodule.mem_map_of_mem hc,
      fun s i ↦ by rw [regularTypeIGRCMap_apply, permAct_apply, hemb_val, hproj_apply]⟩
  have hproj_ne : ∀ c : Fin n → F, c ≠ 0 → projWord c ≠ 0 := fun c hc0 h0 ↦ by
    obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hc0
    have hval := congrFun h0 (finProdFinEquiv (⟨0, by omega⟩, i₁))
    rw [hproj_apply, pow_zero, Equiv.Perm.one_apply, Pi.zero_apply] at hval; exact hi₁ hval
  let res : C →ₗ[F] (Fin j → F) :=
    { toFun := fun x t ↦ x.1 (orb t), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  by_cases hres_inj : Function.Injective res
  · let C_O : TauCeti.LinearCode F (Fin j) := LinearMap.range res
    have hdim_O : Module.finrank F C_O = k := LinearMap.finrank_range_of_inj hres_inj
    have hCO_ne : C_O ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim_O; omega
    have hsing := bSymbolSingletonBound hr1 hrj hCO_ne; rw [hdim_O] at hsing
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hCO_ne
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂, hdist⟩ :=
      TauCeti.exists_bSymbolDist_eq_bSymbolMinDist (b := r) (C := (C_O : Set _))
        ⟨z, hz, 0, C_O.zero_mem, hz0⟩
    set u₀ := u₁ - u₂
    have hu₀_mem : u₀ ∈ C_O := C_O.sub_mem hu₁ hu₂
    have hu₀_ne : u₀ ≠ 0 := sub_ne_zero.mpr hu₁₂
    have hu₀_wt : TauCeti.bSymbolWeight r u₀ ≤ j - k + r := by
      rw [← TauCeti.bSymbolDist_eq_bSymbolWeight_sub, hdist]; exact hsing
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hu₀_mem
    have hx_ne : x.1 ≠ 0 := fun h0 ↦ hu₀_ne (by
      have hx0 : x = 0 := Subtype.ext h0; rw [← hx, hx0, map_zero])
    have : NeZero j := ⟨Nat.ne_of_gt hj_pos⟩
    have hread_iff : ∀ t : Fin j, TauCeti.bSymbolRead r j u₀ t ≠ 0 ↔
        ∃ s : Fin T.card, projWord x.1 (finProdFinEquiv (s, orb t)) ≠ 0 := fun t ↦ by
      rw [ne_eq, funext_iff, not_forall]
      refine ⟨fun ⟨s', hs'⟩ ↦ ⟨⟨s'.1, by omega⟩, ?_⟩, fun ⟨s, hs⟩ ↦ ⟨⟨s.1, by omega⟩, ?_⟩⟩
      · rw [TauCeti.bSymbolRead_apply_val, Pi.zero_apply, ← hx] at hs'
        change x.1 (orb ⟨(t.1 + s'.1) % j, _⟩) ≠ 0 at hs'
        rwa [← horb_mod, add_comm, pow_add, Equiv.Perm.mul_apply, ← hproj_apply x.1 ⟨s'.1, _⟩]
          at hs'
      · rw [TauCeti.bSymbolRead_apply_val, Pi.zero_apply, ← hx]
        change x.1 (orb ⟨(t.1 + s.1) % j, _⟩) ≠ 0
        rwa [← horb_mod, add_comm, pow_add, Equiv.Perm.mul_apply, ← hproj_apply x.1 s]
    have hwt_y : blockWeight T.card n (projWord x.1) ≤ n - k + r := by
      rw [blockWeight_def]
      set P : Fin n → Prop := fun i ↦ ∃ s : Fin T.card, projWord x.1 (finProdFinEquiv (s, i)) ≠ 0
      change (Finset.univ.filter P).card ≤ n - k + r
      have hsplit : (Finset.univ.filter P).card ≤ (O.filter P).card + Oᶜ.card := by
        refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_union_le _ _)
        by_cases hiO : i ∈ O
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiO, (Finset.mem_filter.mp hi).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_compl.mpr hiO)
      have hO_eq : (O.filter P).card = TauCeti.bSymbolWeight r u₀ := by
        rw [TauCeti.bSymbolWeight_def, hammingNorm]; symm
        refine Finset.card_bij (fun t _ ↦ orb t)
          (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem orb (Finset.mem_univ t),
            (hread_iff t).mp (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ _ _ h ↦ horb_inj h) fun i hi ↦ ?_
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).1
        exact ⟨t, Finset.mem_filter.mpr
          ⟨Finset.mem_univ t, (hread_iff t).mpr (Finset.mem_filter.mp hi).2⟩, rfl⟩
      omega
    exact (subBlockMinDist_le (regularTypeIGRC C σ m) hT_card).trans
      ((blockMinDist_le_blockWeight (hproj_mem x.1 x.2) (hproj_ne x.1 hx_ne)).trans hwt_y)
  · rw [injective_iff_map_eq_zero] at hres_inj; push Not at hres_inj
    obtain ⟨x, hx0, hx_ne0⟩ := hres_inj
    have hx_ne : x.1 ≠ 0 := fun h0 ↦ hx_ne0 (Subtype.ext h0)
    have hwt_y : blockWeight T.card n (projWord x.1) ≤ n - k + r := by
      rw [blockWeight_def]
      have hsub : (Finset.univ.filter fun i : Fin n ↦
          ∃ s : Fin T.card, projWord x.1 (finProdFinEquiv (s, i)) ≠ 0) ⊆ Oᶜ := fun i hi ↦
        Finset.mem_compl.mpr fun hiO ↦ by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hiO
          obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hi).2
          apply hs; rw [hproj_apply, ← Equiv.Perm.mul_apply, ← pow_add, horb_mod]
          exact congrFun hx0 ⟨(s.1 + t.1) % j, Nat.mod_lt _ hj_pos⟩
      have hcard := (Finset.card_le_card hsub).trans_eq hOc_card; omega
    exact (subBlockMinDist_le (regularTypeIGRC C σ m) hT_card).trans
      ((blockMinDist_le_blockWeight (hproj_mem x.1 x.2) (hproj_ne x.1 hx_ne)).trans hwt_y)

/-- **Theorem 2 (matrix form) — SBDH Singleton upper bound for regular Type-I GRCs**
(`\label{Theo_MDS_bound}`, lines 1116–1122): for `G : Matrix (Fin k) (Fin n) F` with linearly
independent rows over `F`, permutation `σ : Equiv.Perm (Fin n)` with `k ≤ maxCycleLen σ`, and
`1 ≤ r ≤ m ≤ k`, the regular Type-I GRC `typeIGRCCode G (fun s ↦ ((σ ^ s.1)⁻¹).permMatrix F)`
generated by `(G, G A, ..., G A^{m-1})` satisfies `subBlockMinDist C r ≤ n - k + r`. -/
theorem subBlockMinDist_typeIGRCCode_regular_le {F : Type*} [Field F] [DecidableEq F]
    {k m n r : ℕ} {G : Matrix (Fin k) (Fin n) F} (hG : LinearIndependent F G.row)
    {σ : Equiv.Perm (Fin n)} (hr1 : 1 ≤ r) (hrm : r ≤ m) (hmk : m ≤ k)
    (hkσ : k ≤ maxCycleLen σ) :
    subBlockMinDist (typeIGRCCode G (fun s : Fin m ↦ ((σ ^ s.1)⁻¹).permMatrix F)) r ≤
      n - k + r := by
  have hG_inj : Function.Injective G.vecMulLinear := (injective_iff_map_eq_zero _).mpr fun v hv ↦
    funext (Fintype.linearIndependent_iff.mp hG v (funext fun j ↦ by
      simpa [Matrix.vecMul_apply, dotProduct] using congrFun hv j))
  have hdim : Module.finrank F G.generatedBy = k := by
    rw [Matrix.generatedBy_def, LinearMap.finrank_range_of_inj hG_inj,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [← regularTypeIGRC_eq_typeIGRCCode ((G.generatedBy.isGeneratorMatrix_def G).mpr rfl) σ m]
  exact (subBlockMinDist_regularTypeIGRC_le hr1 hrm (hdim.symm ▸ hmk) (hdim.symm ▸ hkσ)).trans_eq
    (by rw [hdim])

/-- **Sharpness witness for `subBlockMinDist_regularTypeIGRC_le`**: an explicit proper full-length
$[3, 2, 2]_2$ linear code `C` and cyclic shift `σ = TauCeti.cyclicShiftPerm 3` (`maxCycleLen σ = 3`)
attaining exact equality `subBlockMinDist (regularTypeIGRC C σ 2) r = 3 - 2 + r` for `1 ≤ r ≤ 2`. -/
theorem exists_sharp_subBlockMinDist_regularTypeIGRC :
    ∃ (C : TauCeti.LinearCode (ZMod 2) (Fin 3)) (σ : Equiv.Perm (Fin 3)),
      C ≠ ⊤ ∧ IsFullLength (C : Set (Fin 3 → ZMod 2)) ∧
        Module.finrank (ZMod 2) C = 2 ∧ maxCycleLen σ = 3 ∧
        ∀ r : ℕ, 1 ≤ r → r ≤ 2 →
          subBlockMinDist (regularTypeIGRC C σ 2) r = 3 - Module.finrank (ZMod 2) C + r := by
  let G : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
    Matrix.of fun i j ↦ if i.1 = j.1 ∨ j.1 = 2 then 1 else 0
  let C : TauCeti.LinearCode (ZMod 2) (Fin 3) := G.generatedBy
  let σ : Equiv.Perm (Fin 3) := TauCeti.cyclicShiftPerm 3
  have hG_li := linearIndependent_fin2_row G 0 1 (by decide) (by decide)
  obtain ⟨htype, _, hdimA, hdist2⟩ := regular2BlockZMod2_props G σ 3 hG_li
    (fun h ↦ absurd (congrFun h 0) (by decide)) (by decide)
    (fun b₀ b₁ hb ↦ by cases b₀ <;> cases b₁ <;> first | contradiction | decide)
  have hreg_eq : regularTypeIGRC C σ 2 = typeIGRCCode G (permSeq2 σ) :=
    regularTypeIGRC_eq_typeIGRCCode ((C.isGeneratorMatrix_def G).mpr rfl) σ 2
  have hdim : Module.finrank (ZMod 2) C = 2 := by
    have heq := (regularTypeIGRC_cyclicShiftPerm_equiv_bSymbol (by decide : 1 ≤ 2) C).1
    rwa [hreg_eq, hdimA, eq_comm] at heq
  have hne_top : C ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim; omega
  have hfull : IsFullLength (C : Set (Fin 3 → ZMod 2)) :=
    (isFullLength_iff _).mpr fun j ↦ by
      fin_cases j <;> first
        | exact ⟨G.row 0, Matrix.row_mem_generatedBy G 0, by decide⟩
        | exact ⟨G.row 1, Matrix.row_mem_generatedBy G 1, by decide⟩
  have hG_min : (G.generatedBy : Set (Fin 3 → ZMod 2)).hammingMinDist = 2 := by
    have hne : G.generatedBy.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
      have hm : G.row 0 ∈ G.generatedBy := Matrix.row_mem_generatedBy G 0
      rw [← Submodule.mem_toAddSubgroup, hbot, AddSubgroup.mem_bot] at hm
      exact absurd (congrFun hm 0) (by decide)
    refine le_antisymm ((Set.hammingMinDist_le_hammingNorm G.generatedBy.zero_mem
      (Matrix.row_mem_generatedBy G 0) (fun h ↦ absurd (congrFun h 0) (by decide))).trans_eq
      (by decide)) ((Set.le_hammingMinDist_iff_hammingNorm hne).mpr fun x hx hx0 ↦ ?_)
    obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp (hx : x ∈ G.generatedBy)
    exact forall_fin2_ne_zero_zmod2_local (P := fun u ↦ 2 ≤ hammingNorm (u ᵥ* G))
      (fun b₀ b₁ hb ↦ by cases b₀ <;> cases b₁ <;> first | contradiction | decide)
      u (fun h ↦ hx0 (by simp [h]))
  refine ⟨C, σ, hne_top, hfull, hdim, maxCycleLen_cyclicShiftPerm (by decide), fun r hr1 hr2 ↦ ?_⟩
  rw [hdim, hreg_eq]
  rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
  · rw [subBlockMinDist_one_typeIGRC (by decide : 1 ≤ 2) G htype, hG_min]
  · rw [subBlockMinDist_self, hdist2]

end RegularTypeISingletonBound

end Papers.arxiv_2511_15207
