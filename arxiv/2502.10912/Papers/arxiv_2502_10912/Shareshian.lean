/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Colarusso, Sam Evens, "Orbits on a
   product of two flags and a line and the Bruhat order, I", arXiv:2502.10912,
   https://arxiv.org/abs/2502.10912, DOI: https://doi.org/10.1016/j.jpaa.2025.108100. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10912.StandardForm

/-!
# The $i$-Shareshian Intersection Theorem and $i$-Shareshian Pairs

Section 3 (`\label{s:reps}`, `\label{note:iandtildeflags}`--`\label{d:standardizedpair}`) of
Colarusso--Evens (`arXiv:2502.10912`) over an arbitrary field $K$.

## Main declarations

* `Papers.arxiv_2502_10912.tildeFlag`, `shiftedFlag`, `tildeFlag_mem_borelOrbit`,
  `shiftedFlag_mem_shiftedBorelOrbit`, `diagonalTorus_stabilizes_tildeFlag`,
  `diagonalTorus_stabilizes_shiftedFlag`: $H$-stable coordinate flags $\widetilde{\mathcal{F}}$
  and $\mathcal{F}^i$ associated to an $i$-standard flag.
* `Papers.arxiv_2502_10912.stabOrbit_eq_borelOrbit_inter_shiftedBorelOrbit`,
  `Papers.arxiv_2502_10912.exists_stabOrbit_eq_inter_iff`: $S_i \cdot F = (B \cdot F) \cap
  (B^i \cdot F)$ over an arbitrary field $K$.
* `Papers.arxiv_2502_10912.IsGeometricShareshianPair`, `GeometricShareshianPair`,
  `stabOrbitEquivGeometricShareshianPair`: geometric $i$-Shareshian pairs.
* `Papers.arxiv_2502_10912.shareshianMap`, `IsShareshianPair`, `ShareshianPair`,
  `shareshianMapEquiv`, `isShareshianPair_iff`: the $i$-Shareshian map $\mathrm{Sh}_i$ and its
  combinatorial image characterization $\mathcal{S}p_i$.
* `Papers.arxiv_2502_10912.IsStandardizedShareshianPair`, `standardizedShareshianMap`,
  `standardizedShareshianMapEquiv`: standardized $i$-Shareshian pairs.

## Source correspondence

Source file: `Sinew.tex` (`arXiv:2502.10912`, Section 3
`\label{s:reps}`):

* `\label{note:iandtildeflags}`,
  `\label{eq:i-flag}`: `tildeFlag`, `shiftedFlag`, orbit membership, and $H$-stable uniqueness.
* `\label{thm:introiSh}`, `\label{eq:intersect}`:
  `stabOrbit_eq_borelOrbit_inter_shiftedBorelOrbit`, `exists_stabOrbit_eq_inter_iff`.
* `\label{d:geoShpair}`, `\label{r:whatisdelta}`: `GeometricShareshianPair`,
  `shareshianMap`, `IsShareshianPair`, `ShareshianPair`, `shareshianMapEquiv`,
  `isShareshianPair_iff`.
* `\label{eq:differentparams}`, `\label{d:standardizedpair}`: `decoratedPermAtEquivShareshianPair`,
  `stdFlagEquivShareshianPair`, `standardizedShareshianMap`, `standardizedShareshianMapEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_10912

open Matrix Module Module.CompleteFlag

private lemma nontrivial_units_of_infinite (K : Type*) [Field K] [Infinite K] : Nontrivial Kˣ := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({(0 : K), 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact ⟨⟨Units.mk0 x hx.1, 1, fun h ↦ hx.2 (congrArg Units.val h)⟩⟩
private lemma permFlag_eq_of_mem_borelOrbit {K : Type*} [Field K] {n : ℕ}
    {u₁ u₂ : Equiv.Perm (Fin n)} (h : TauCeti.permutationGL (k := K) u₁ • stdCompleteFlag K n ∈
      MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
        (TauCeti.permutationGL (k := K) u₂ • stdCompleteFlag K n)) : u₁ = u₂ := by
  have h1 : TauCeti.permutationGL (k := K) u₁ • stdCompleteFlag K n ∈ bruhatCell K u₁ := by
    rw [bruhatCell_eq_borel_orbit]; exact MulAction.mem_orbit_self _
  have h2 : TauCeti.permutationGL (k := K) u₁ • stdCompleteFlag K n ∈ bruhatCell K u₂ := by
    rw [bruhatCell_eq_borel_orbit]; exact h
  by_contra hne; exact Set.disjoint_left.1 (disjoint_bruhatCell_iff.2 hne) h1 h2
private lemma permFlag_eq_of_mem_shiftedBorelOrbit {K : Type*} [Field K] {n : ℕ} {i : Fin n}
    {u₁ u₂ : Equiv.Perm (Fin n)} (h : TauCeti.permutationGL (k := K) u₁ • stdCompleteFlag K n ∈
      MulAction.orbit (shiftedBorel K i)
        (TauCeti.permutationGL (k := K) u₂ • stdCompleteFlag K n)) : u₁ = u₂ := by
  obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 h
  have hb' : (b : GL (Fin n) K) ∈ (TauCeti.upperTriangularGroup (Fin n) K).map
      (MulAut.conj (TauCeti.permutationGL (k := K) (iCycle i))).toMonoidHom := by
    rw [← shiftedBorel_eq_map_conj]; exact b.2
  obtain ⟨b₀, hb₀, hconj⟩ := Subgroup.mem_map.1 hb'
  have h1 : TauCeti.permutationGL (k := K) (iCycle i)⁻¹ * (b : GL (Fin n) K) *
      TauCeti.permutationGL (k := K) (iCycle i) = b₀ := by
    rw [← hconj, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_inv]; group
  have hact : b₀ • (TauCeti.permutationGL (k := K) ((iCycle i)⁻¹ * u₂) • stdCompleteFlag K n) =
      TauCeti.permutationGL (k := K) ((iCycle i)⁻¹ * u₁) • stdCompleteFlag K n := by
    rw [← h1, mul_assoc, mul_smul, mul_smul, map_mul, mul_smul,
      ← mul_smul (TauCeti.permutationGL (k := K) (iCycle i)), ← map_mul, mul_inv_cancel, map_one,
      one_smul, show (b : GL (Fin n) K) • (TauCeti.permutationGL (k := K) u₂ •
        stdCompleteFlag K n) = _ from hb, ← mul_smul, ← map_mul]
  exact mul_left_cancel (permFlag_eq_of_mem_borelOrbit ⟨⟨b₀, hb₀⟩, hact⟩)

/-! ### Torus-stable flags $\tilde{\mathcal{F}}$ and $\mathcal{F}^i$ -/

section TildeAndShiftedFlags
variable (K : Type*) [Field K] {n : ℕ}

private lemma hatMapGL_congr {i : Fin n} {Δ₁ Δ₂ : Finset (Fin n)} (h₁ : Δ₁.Nonempty)
    (h₂ : Δ₂.Nonempty) (hm₁ : Δ₁.max' h₁ = i) (hm₂ : Δ₂.max' h₂ = i) (heq : Δ₁ = Δ₂) :
    hatMapGL K i Δ₁ h₁ hm₁ = hatMapGL K i Δ₂ h₂ hm₂ := by subst heq; rfl
private lemma deltaCycle_congr {i : Fin n} {Δ₁ Δ₂ : Finset (Fin n)} (h₁ : Δ₁.Nonempty)
    (h₂ : Δ₂.Nonempty) (hm₁ : Δ₁.max' h₁ = i) (hm₂ : Δ₂.max' h₂ = i) (heq : Δ₁ = Δ₂) :
    deltaCycle i Δ₁ h₁ hm₁ = deltaCycle i Δ₂ h₂ hm₂ := by subst heq; rfl

/-- Notation `\label{note:iandtildeflags}`: $\tilde{\mathcal{F}} = w_{\mathcal{F}} \cdot
\mathcal{E} \in B \cdot \mathcal{F}$. -/
noncomputable def tildeFlag {i : Fin n} (F : StandardFlag K i) : CompleteFlag K n (Fin n → K) :=
  TauCeti.permutationGL (k := K) (decoratedPermOfStdFlag K i F).1.perm • stdCompleteFlag K n
/-- Definitional unfolding of `tildeFlag`. -/
theorem tildeFlag_def {i : Fin n} (F : StandardFlag K i) : tildeFlag K F =
    TauCeti.permutationGL (k := K) (decoratedPermOfStdFlag K i F).1.perm •
      stdCompleteFlag K n := by rfl
/-- Notation `\label{note:iandtildeflags}`: $\mathcal{F}^i = (\tau_{\Delta_{\mathcal{F}}}
w_{\mathcal{F}}) \cdot \mathcal{E} \in B^i \cdot \mathcal{F}$. -/
noncomputable def shiftedFlag {i : Fin n} (F : StandardFlag K i) : CompleteFlag K n (Fin n → K) :=
  TauCeti.permutationGL (k := K) (deltaCycle i (decoratedPermOfStdFlag K i F).1.subset
      (decoratedPermOfStdFlag K i F).1.nonempty (decoratedPermOfStdFlag K i F).2 *
    (decoratedPermOfStdFlag K i F).1.perm) • stdCompleteFlag K n
/-- Definitional unfolding of `shiftedFlag`. -/
theorem shiftedFlag_def {i : Fin n} (F : StandardFlag K i) : shiftedFlag K F =
    TauCeti.permutationGL (k := K) (deltaCycle i (decoratedPermOfStdFlag K i F).1.subset
        (decoratedPermOfStdFlag K i F).1.nonempty (decoratedPermOfStdFlag K i F).2 *
      (decoratedPermOfStdFlag K i F).1.perm) • stdCompleteFlag K n := by rfl
/-- Simplification $\mathcal{F}^i = \pi_{\mathcal{F}} \cdot \mathcal{E}$. -/
theorem shiftedFlag_eq_perm_smul {i : Fin n} (F : StandardFlag K i) :
    shiftedFlag K F = TauCeti.permutationGL (k := K) F.perm • stdCompleteFlag K n := by
  rw [shiftedFlag_def,
    deltaCycle_congr _ F.delta_nonempty _ F.delta_max' (decoratedPermOfStdFlag_subset K i F),
    decoratedPermOfStdFlag_perm, mul_inv_cancel_left]
/-- Proposition `\label{p:iandtildeflags}`: $\tilde{\mathcal{F}} \in B \cdot \mathcal{F}$. -/
theorem tildeFlag_mem_borelOrbit {i : Fin n} (F : StandardFlag K i) :
    tildeFlag K F ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F.1 := by
  obtain ⟨b, hb, hbeq⟩ := exists_borel_smul_permFlag_eq_stdFlag K i (decoratedPermOfStdFlag K i F)
  rw [stdFlagOfDecoratedPerm_decoratedPermOfStdFlag, ← tildeFlag_def] at hbeq
  exact ⟨⟨b⁻¹, inv_mem hb⟩, by change b⁻¹ • F.1 = _; rw [← hbeq, inv_smul_smul]⟩
/-- Proposition `\label{p:iandtildeflags}`: $\mathcal{F}^i \in B^i \cdot \mathcal{F}$. -/
theorem shiftedFlag_mem_shiftedBorelOrbit {i : Fin n} (F : StandardFlag K i) :
    shiftedFlag K F ∈ MulAction.orbit (shiftedBorel K i) F.1 := by
  obtain ⟨b, hb, hbeq⟩ :=
    exists_shiftedBorel_smul_cyclePermFlag_eq_stdFlag K i (decoratedPermOfStdFlag K i F)
  rw [stdFlagOfDecoratedPerm_decoratedPermOfStdFlag, ← shiftedFlag_def] at hbeq
  exact ⟨⟨b⁻¹, inv_mem hb⟩, by change b⁻¹ • F.1 = _; rw [← hbeq, inv_smul_smul]⟩
/-- Every coordinate flag $w \cdot \mathcal{E}$ is stabilized by the diagonal torus $H$. -/
theorem diagonalTorus_le_stabilizer_permFlag (w : Equiv.Perm (Fin n)) :
    TauCeti.diagonalTorus K n ≤ MulAction.stabilizer (GL (Fin n) K)
      (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) := fun _ hg ↦
  MulAction.mem_stabilizer_iff.2 ((mem_stabilizer_borel_permFlag_iff K w).2
    ((mem_borelInterConjBorel_iff K w).1 (diagonalTorus_le_borelInterConjBorel K w hg))).2
/-- Proposition `\label{p:iandtildeflags}`: $\tilde{\mathcal{F}}$ is $H$-stable. -/
theorem diagonalTorus_stabilizes_tildeFlag {i : Fin n} (F : StandardFlag K i) :
    TauCeti.diagonalTorus K n ≤ MulAction.stabilizer (GL (Fin n) K) (tildeFlag K F) := by
  rw [tildeFlag_def]; exact diagonalTorus_le_stabilizer_permFlag K _
/-- Proposition `\label{p:iandtildeflags}`: $\mathcal{F}^i$ is $H$-stable. -/
theorem diagonalTorus_stabilizes_shiftedFlag {i : Fin n} (F : StandardFlag K i) :
    TauCeti.diagonalTorus K n ≤ MulAction.stabilizer (GL (Fin n) K) (shiftedFlag K F) := by
  rw [shiftedFlag_eq_perm_smul]; exact diagonalTorus_le_stabilizer_permFlag K F.perm
/-- Identity $\mathcal{F}^i = \tau_{\Delta_{\mathcal{F}}} \cdot \tilde{\mathcal{F}}$. -/
theorem shiftedFlag_eq_deltaCycle_smul_tildeFlag {i : Fin n} (F : StandardFlag K i) :
    shiftedFlag K F = TauCeti.permutationGL (k := K)
      (deltaCycle i F.delta F.delta_nonempty F.delta_max') • tildeFlag K F := by
  rw [shiftedFlag_def, tildeFlag_def,
    deltaCycle_congr _ F.delta_nonempty _ F.delta_max' (decoratedPermOfStdFlag_subset K i F),
    map_mul, mul_smul]
/-- Proposition `\label{p:iandtildeflags}`: if $\Delta_{\mathcal{F}} = \{i\}$, then
$\mathcal{F} = \tilde{\mathcal{F}} = \mathcal{F}^i$. -/
theorem tildeFlag_eq_shiftedFlag_of_no_hats {i : Fin n} (F : StandardFlag K i)
    (hno : (decoratedPermOfStdFlag K i F).1.1.2 = {i}) :
    F.1 = tildeFlag K F ∧ tildeFlag K F = shiftedFlag K F := by
  have hd : F.delta = {i} := (decoratedPermOfStdFlag_subset K i F).symm.trans hno
  have hts : tildeFlag K F = shiftedFlag K F := by
    rw [shiftedFlag_eq_deltaCycle_smul_tildeFlag, deltaCycle_congr _ (Finset.singleton_nonempty i)
      _ (Finset.max'_singleton i) hd, deltaCycle_singleton, map_one, one_smul]
  have hhat : hatMapGL K i F.delta F.delta_nonempty F.delta_max' = 1 := by
    apply Units.ext; ext r c; rw [hatMapGL_apply, hd, Finset.erase_singleton]
    by_cases hrc : r = c <;> simp [hrc, Matrix.one_apply_ne]
  have hstd : F.1 = shiftedFlag K F := by
    conv_lhs => rw [← stdFlagOfDecoratedPerm_decoratedPermOfStdFlag K i F]
    rw [stdFlagOfDecoratedPerm_eq_hatMapGL_smul, ← shiftedFlag_def, hatMapGL_congr K _
      F.delta_nonempty _ F.delta_max' (decoratedPermOfStdFlag_subset K i F), hhat, one_smul]
  exact ⟨hstd.trans hts.symm, hts⟩
private lemma permFlag_subspace (w : Equiv.Perm (Fin n)) (m : Fin (n + 1)) :
    (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n).subspace m = Submodule.span K
      ((fun k : Fin n ↦ (Pi.single (w k) (1 : K) : Fin n → K)) ''
        {k : Fin n | k.val < m.val}) := by
  rw [smul_subspace, stdCompleteFlag_subspace, Module.Basis.flag, Submodule.map_span,
    ← Set.image_comp]; congr 1; ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, Matrix.mulVecLin_apply,
    Pi.basisFun_apply]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [permutationGL_mulVec, show (Pi.single k (1 : K) : Fin n → K) ∘ w.symm =
    Pi.single (w k) (1 : K) from by ext r; simp [Pi.single_apply, Equiv.symm_apply_eq]]
/-- Equation `\label{eq:wflag}`: explicit span formula for $\tilde{\mathcal{F}}$. -/
theorem tildeFlag_subspace {i : Fin n} (F : StandardFlag K i) (m : Fin (n + 1)) :
    (tildeFlag K F).subspace m = Submodule.span K ((fun k : Fin n ↦
      (Pi.single ((decoratedPermOfStdFlag K i F).1.perm k) (1 : K) : Fin n → K)) ''
        {k : Fin n | k.val < m.val}) := by rw [tildeFlag_def, permFlag_subspace]
/-- Coordinate-vanishing characterization of $\tilde{\mathcal{F}}$. -/
theorem mem_tildeFlag_subspace_iff {i : Fin n} (F : StandardFlag K i) (m : Fin (n + 1))
    (v : Fin n → K) : v ∈ (tildeFlag K F).subspace m ↔
      ∀ j : Fin n, m ≤ ((decoratedPermOfStdFlag K i F).1.perm⁻¹ j).castSucc → v j = 0 := by
  rw [tildeFlag_def, mem_permutationGL_smul_stdCompleteFlag_iff]; rfl
/-- Equation `\label{eq:i-flag}`: explicit span formula for $\mathcal{F}^i$. -/
theorem shiftedFlag_subspace {i : Fin n} (F : StandardFlag K i) (m : Fin (n + 1)) :
    (shiftedFlag K F).subspace m = Submodule.span K ((fun k : Fin n ↦
      (Pi.single (F.idx k) (1 : K) : Fin n → K)) '' {k : Fin n | k.val < m.val}) := by
  rw [shiftedFlag_eq_perm_smul, permFlag_subspace]; simp_rw [F.perm_apply]
/-- Coordinate-vanishing characterization of $\mathcal{F}^i$. -/
theorem mem_shiftedFlag_subspace_iff {i : Fin n} (F : StandardFlag K i) (m : Fin (n + 1))
    (v : Fin n → K) : v ∈ (shiftedFlag K F).subspace m ↔
      ∀ j : Fin n, m ≤ (F.perm⁻¹ j).castSucc → v j = 0 := by
  rw [shiftedFlag_eq_perm_smul, mem_permutationGL_smul_stdCompleteFlag_iff]; rfl
/-- Over any field $K$ with nontrivial $K^\times$, every $H$-stable flag is a coordinate flag. -/
theorem exists_perm_eq_smul_of_diagonalTorus_le [Nontrivial Kˣ] {G : CompleteFlag K n (Fin n → K)}
    (hG : TauCeti.diagonalTorus K n ≤ MulAction.stabilizer (GL (Fin n) K) G) :
    ∃ w : Equiv.Perm (Fin n), G = TauCeti.permutationGL (k := K) w • stdCompleteFlag K n := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne Kˣ; let a : Kˣ := u * v⁻¹
  have haK : (a : K) - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ huv (mul_inv_eq_one.1 (Units.ext h))
  let S (m : Fin (n + 1)) : Finset (Fin n) :=
    Finset.univ.filter fun j ↦ (Pi.single j (1 : K) : Fin n → K) ∈ G.subspace m
  have hspan (m : Fin (n + 1)) : G.subspace m = Submodule.span K
      (Set.range fun j : S m ↦ (Pi.single j.1 (1 : K) : Fin n → K)) := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.2 fun _ ⟨j, hj⟩ ↦
      hj ▸ (Finset.mem_filter.1 j.2).2)
    rw [show x = ∑ j : Fin n, x j • (Pi.single j (1 : K) : Fin n → K) from by
      ext r; simp [Finset.sum_apply, Pi.single_apply]]
    refine Submodule.sum_mem _ fun j _ ↦ ?_; by_cases hxj : x j = 0
    · simp [hxj]
    · let t : Fin n → Kˣ := fun r ↦ if r = j then a else 1
      have hhx : (TauCeti.diagGL t : GL (Fin n) K) • x ∈ G.subspace m := by
        rw [← congrArg (fun F ↦ F.subspace m) (MulAction.mem_stabilizer_iff.1
          (hG (TauCeti.mem_diagonalTorus_iff_exists_diagGL.2 ⟨t, rfl⟩))), smul_subspace]
        exact Submodule.mem_map_of_mem hx
      have hej : (Pi.single j (1 : K) : Fin n → K) ∈ G.subspace m := by
        rw [show (Pi.single j (1 : K) : Fin n → K) = (((a : K) - 1) * x j)⁻¹ •
            ((TauCeti.diagGL t : GL (Fin n) K) • x - x) by
          rw [show (TauCeti.diagGL t : GL (Fin n) K) • x - x =
              (((a : K) - 1) * x j) • (Pi.single j (1 : K) : Fin n → K) by
            ext r; change ((TauCeti.diagGL t : Matrix (Fin n) (Fin n) K) *ᵥ x) r - x r = _
            rw [TauCeti.diagGL_coe, Matrix.mulVec_diagonal]
            by_cases hrj : r = j <;> simp [t, hrj, sub_mul],
            smul_smul, inv_mul_cancel₀ (mul_ne_zero haK hxj), one_smul]]
        exact (G.subspace m).smul_mem _ ((G.subspace m).sub_mem hhx hx)
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hej⟩⟩, rfl⟩)
  have hcard (m : Fin (n + 1)) : (S m).card = m.val := by
    have hli : LinearIndependent K (fun j : S m ↦ (Pi.single j.1 (1 : K) : Fin n → K)) := by
      rw [show (fun j : S m ↦ (Pi.single j.1 (1 : K) : Fin n → K)) =
        (Pi.basisFun K (Fin n)) ∘ Subtype.val from funext fun j ↦ by simp [Pi.basisFun_apply]]
      exact (Pi.basisFun K (Fin n)).linearIndependent.comp Subtype.val Subtype.val_injective
    have hfr := G.finrank_subspace m
    rwa [hspan m, finrank_span_eq_card hli, Fintype.card_coe] at hfr
  have hmono : Monotone S := fun _ _ hle _ hj ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, G.mono hle (Finset.mem_filter.1 hj).2⟩
  have hcard1 (k : Fin n) : (S k.succ \ S k.castSucc).card = 1 := by
    rw [Finset.card_sdiff_of_subset (hmono (Fin.castSucc_le_succ k)),
      hcard k.succ, hcard k.castSucc, Fin.val_succ, Fin.val_castSucc]; omega
  let wFun (k : Fin n) : Fin n := Classical.choose (Finset.card_eq_one.1 (hcard1 k))
  have hwFun (k : Fin n) : wFun k ∈ S k.succ ∧ wFun k ∉ S k.castSucc :=
    Finset.mem_sdiff.1 (Classical.choose_spec (Finset.card_eq_one.1 (hcard1 k)) ▸
      Finset.mem_singleton_self _)
  let w : Equiv.Perm (Fin n) := Equiv.ofBijective wFun (Finite.injective_iff_bijective.1
    fun k₁ k₂ h ↦ by
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact ((hwFun k₂).2 (h ▸ hmono (Fin.le_def.2 (Nat.succ_le_of_lt hlt)) (hwFun k₁).1)).elim
      · rfl
      · exact ((hwFun k₁).2 (h.symm ▸ hmono (Fin.le_def.2 (Nat.succ_le_of_lt hgt))
          (hwFun k₂).1)).elim)
  refine ⟨w, CompleteFlag.ext (funext fun m ↦ ?_)⟩
  have himg : (Finset.univ.filter fun k : Fin n ↦ k.val < m.val).image w = S m := by
    refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
      exact hmono (Fin.le_def.2 (Nat.succ_le_of_lt (Finset.mem_filter.1 hk).2)) (hwFun k).1
    · rw [Finset.card_image_of_injective _ w.injective, hcard m,
        show (Finset.univ.filter fun k : Fin n ↦ k.val < m.val) =
            Finset.univ.map (Fin.castLEEmb (Nat.le_of_lt_succ m.isLt)) by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.coe_castLEEmb, Fin.ext_iff]
          exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩,
        Finset.card_map, Finset.card_fin]
  rw [permFlag_subspace, hspan m]; congr 1; ext v
  simp only [Set.mem_range, Subtype.exists, ← himg, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, hv⟩ ↦ ⟨k, hk, hv⟩, fun ⟨k, hk, hv⟩ ↦ ⟨w k, ⟨k, hk, rfl⟩, hv⟩⟩
/-- Uniqueness of the $H$-stable flag in $B \cdot \mathcal{F}$
when $K^\times$ is nontrivial. -/
theorem tildeFlag_eq_of_mem_borelOrbit_of_nontrivial_units [Nontrivial Kˣ] {i : Fin n}
    (F : StandardFlag K i) {G : CompleteFlag K n (Fin n → K)}
    (horb : G ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F.1)
    (hH : TauCeti.diagonalTorus K n ≤ MulAction.stabilizer (GL (Fin n) K) G) :
    G = tildeFlag K F := by
  obtain ⟨u, rfl⟩ := exists_perm_eq_smul_of_diagonalTorus_le K hH
  have hsame := MulAction.orbit_eq_iff.2 (tildeFlag_mem_borelOrbit K F) ▸ horb
  rw [tildeFlag_def] at hsame ⊢; rw [permFlag_eq_of_mem_borelOrbit hsame]
/-- Uniqueness of the $H$-stable flag in $B^i \cdot \mathcal{F}$
when $K^\times$ is nontrivial. -/
theorem shiftedFlag_eq_of_mem_shiftedBorelOrbit_of_nontrivial_units [Nontrivial Kˣ] {i : Fin n}
    (F : StandardFlag K i) {G : CompleteFlag K n (Fin n → K)}
    (horb : G ∈ MulAction.orbit (shiftedBorel K i) F.1)
    (hH : TauCeti.diagonalTorus K n ≤ MulAction.stabilizer (GL (Fin n) K) G) :
    G = shiftedFlag K F := by
  obtain ⟨u, rfl⟩ := exists_perm_eq_smul_of_diagonalTorus_le K hH
  have hsame := MulAction.orbit_eq_iff.2 (shiftedFlag_mem_shiftedBorelOrbit K F) ▸ horb
  rw [shiftedFlag_eq_perm_smul] at hsame ⊢; rw [permFlag_eq_of_mem_shiftedBorelOrbit hsame]
/-- Over an infinite field $K$, $\tilde{\mathcal{F}}$ is unique $H$-stable in $B \cdot
\mathcal{F}$. -/
theorem existsUnique_diagonalTorus_stable_in_borelOrbit [Infinite K] {i : Fin n}
    (F : StandardFlag K i) : ∃! G : CompleteFlag K n (Fin n → K),
      G ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F.1 ∧
        TauCeti.diagonalTorus K n ≤ MulAction.stabilizer (GL (Fin n) K) G :=
  let _ := nontrivial_units_of_infinite K
  ⟨tildeFlag K F, ⟨tildeFlag_mem_borelOrbit K F, diagonalTorus_stabilizes_tildeFlag K F⟩,
    fun _ ⟨horb, hH⟩ ↦ tildeFlag_eq_of_mem_borelOrbit_of_nontrivial_units K F horb hH⟩
/-- Over an infinite field $K$, $\mathcal{F}^i$ is unique $H$-stable in $B^i \cdot \mathcal{F}$. -/
theorem existsUnique_diagonalTorus_stable_in_shiftedBorelOrbit [Infinite K] {i : Fin n}
    (F : StandardFlag K i) : ∃! G : CompleteFlag K n (Fin n → K),
      G ∈ MulAction.orbit (shiftedBorel K i) F.1 ∧
        TauCeti.diagonalTorus K n ≤ MulAction.stabilizer (GL (Fin n) K) G :=
  let _ := nontrivial_units_of_infinite K
  ⟨shiftedFlag K F, ⟨shiftedFlag_mem_shiftedBorelOrbit K F,
      diagonalTorus_stabilizes_shiftedFlag K F⟩,
    fun _ ⟨horb, hH⟩ ↦ shiftedFlag_eq_of_mem_shiftedBorelOrbit_of_nontrivial_units K F horb hH⟩
end TildeAndShiftedFlags

/-! ### The $i$-Shareshian intersection theorem -/

section IntersectionTheorem
variable (K : Type*) [Field K] {n : ℕ}

private lemma mem_borel_of_mem_stab {i : Fin n} {g : GL (Fin n) K} (hg : g ∈ borelLineStab K i) :
    g ∈ TauCeti.upperTriangularGroup (Fin n) K := ((mem_borelLineStab_iff K i).1 hg).1
private lemma mem_shiftedBorel_of_mem_stab {i : Fin n} {g : GL (Fin n) K}
    (hg : g ∈ borelLineStab K i) : g ∈ shiftedBorel K i := by
  have h := hg; rw [← inter_shiftedBorel_eq_borelLineStab] at h; exact (Subgroup.mem_inf.1 h).2
private lemma orbit_stab_subset_borel {i : Fin n} {F G : CompleteFlag K n (Fin n → K)}
    (h : G ∈ MulAction.orbit (borelLineStab K i) F) :
    G ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F :=
  let ⟨s, hs⟩ := h; ⟨⟨s.1, mem_borel_of_mem_stab K s.2⟩, hs⟩
private lemma orbit_stab_subset_shiftedBorel {i : Fin n} {F G : CompleteFlag K n (Fin n → K)}
    (h : G ∈ MulAction.orbit (borelLineStab K i) F) : G ∈ MulAction.orbit (shiftedBorel K i) F :=
  let ⟨s, hs⟩ := h; ⟨⟨s.1, mem_shiftedBorel_of_mem_stab K s.2⟩, hs⟩

/-- Theorem `\label{thm:ShpairsforSi}`: over any field $K$, $S_i \cdot F =
(B \cdot F) \cap (B^i \cdot F)$. -/
theorem stabOrbit_eq_borelOrbit_inter_shiftedBorelOrbit (i : Fin n)
    (F : CompleteFlag K n (Fin n → K)) : MulAction.orbit (borelLineStab K i) F =
      MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F ∩
        MulAction.orbit (shiftedBorel K i) F := by
  refine Set.Subset.antisymm (fun _ h ↦
      ⟨orbit_stab_subset_borel K h, orbit_stab_subset_shiftedBorel K h⟩) (fun G ⟨hGB, hGBi⟩ ↦ ?_)
  obtain ⟨F₀, ⟨hF₀orb, hF₀std⟩, -⟩ := existsUnique_isIStandardForm_in_stabOrbit K i F
  obtain ⟨G₀, ⟨hG₀orb, hG₀std⟩, -⟩ := existsUnique_isIStandardForm_in_stabOrbit K i G
  let Fs : StandardFlag K i := ⟨F₀, hF₀std⟩; let Gs : StandardFlag K i := ⟨G₀, hG₀std⟩
  have htilde : tildeFlag K Gs ∈
      MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) (tildeFlag K Fs) :=
    (MulAction.orbit_eq_iff.2 (MulAction.orbit_eq_iff.2 (orbit_stab_subset_borel K hF₀orb) ▸
      tildeFlag_mem_borelOrbit K Fs)).symm ▸ (MulAction.orbit_eq_iff.2 (MulAction.orbit_eq_iff.2
        hGB ▸ orbit_stab_subset_borel K hG₀orb) ▸ tildeFlag_mem_borelOrbit K Gs)
  rw [tildeFlag_def, tildeFlag_def] at htilde
  have hperm := (permFlag_eq_of_mem_borelOrbit htilde).symm
  have hshift : shiftedFlag K Gs ∈ MulAction.orbit (shiftedBorel K i) (shiftedFlag K Fs) :=
    (MulAction.orbit_eq_iff.2 (MulAction.orbit_eq_iff.2 (orbit_stab_subset_shiftedBorel K hF₀orb) ▸
      shiftedFlag_mem_shiftedBorelOrbit K Fs)).symm ▸ (MulAction.orbit_eq_iff.2
        (MulAction.orbit_eq_iff.2 hGBi ▸ orbit_stab_subset_shiftedBorel K hG₀orb) ▸
          shiftedFlag_mem_shiftedBorelOrbit K Gs)
  rw [shiftedFlag_def, shiftedFlag_def] at hshift
  have hprod := (permFlag_eq_of_mem_shiftedBorelOrbit hshift).symm; rw [← hperm] at hprod
  have hpq : decoratedPermOfStdFlag K i Fs = decoratedPermOfStdFlag K i Gs :=
    Subtype.ext (DecoratedPerm.ext hperm (deltaCycle_injective_on_set (mul_right_cancel hprod)))
  have hFG₀ : F₀ = G₀ := by
    change Fs.1 = Gs.1
    rw [← stdFlagOfDecoratedPerm_decoratedPermOfStdFlag K i Fs,
      ← stdFlagOfDecoratedPerm_decoratedPermOfStdFlag K i Gs, hpq]
  exact (MulAction.orbit_eq_iff.2 hF₀orb).symm ▸ (MulAction.mem_orbit_symm.1 (hFG₀ ▸ hG₀orb))
/-- Corollary `\label{c:intersect}` and `\label{eq:intersect}`: $S_i$-orbits are precisely
nonempty intersections of a $B$-orbit and a $B^i$-orbit. -/
theorem exists_stabOrbit_eq_inter_iff (i : Fin n) (Q : Set (CompleteFlag K n (Fin n → K))) :
    (∃ F : CompleteFlag K n (Fin n → K), Q = MulAction.orbit (borelLineStab K i) F) ↔
      Q.Nonempty ∧ ∃ (F₁ F₂ : CompleteFlag K n (Fin n → K)),
        Q = MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F₁ ∩
          MulAction.orbit (shiftedBorel K i) F₂ :=
  ⟨fun ⟨F, hF⟩ ↦ ⟨⟨F, hF ▸ MulAction.mem_orbit_self F⟩, F, F,
      hF.trans (stabOrbit_eq_borelOrbit_inter_shiftedBorelOrbit K i F)⟩,
    fun ⟨⟨F, hF⟩, _, _, hQ⟩ ↦ ⟨F, by
      have h1 := (MulAction.orbit_eq_iff.2 (hQ ▸ hF).1).symm
      have h2 := (MulAction.orbit_eq_iff.2 (hQ ▸ hF).2).symm
      rw [hQ, stabOrbit_eq_borelOrbit_inter_shiftedBorelOrbit, h1, h2]⟩⟩
end IntersectionTheorem

/-! ### Geometric $i$-Shareshian pairs -/

section GeometricShareshianPairs
variable (K : Type*) [Field K] {n : ℕ}

/-- Definition `\label{d:geoShpair}`: $(Q_B, Q_{B^i})$ is a *geometric $i$-Shareshian pair* if
$Q_B$ is a $B$-orbit, $Q_{B^i}$ is a $B^i$-orbit, and $Q_B \cap Q_{B^i} \ne \emptyset$. -/
def IsGeometricShareshianPair (i : Fin n) (Q₁ Q₂ : Set (CompleteFlag K n (Fin n → K))) : Prop :=
  (∃ F₁ : CompleteFlag K n (Fin n → K),
    Q₁ = MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F₁) ∧
  (∃ F₂ : CompleteFlag K n (Fin n → K), Q₂ = MulAction.orbit (shiftedBorel K i) F₂) ∧
  (Q₁ ∩ Q₂).Nonempty
/-- Definitional characterization of `IsGeometricShareshianPair`. -/
theorem isGeometricShareshianPair_iff (i : Fin n) (Q₁ Q₂ : Set (CompleteFlag K n (Fin n → K))) :
    IsGeometricShareshianPair K i Q₁ Q₂ ↔
      (∃ F₁ : CompleteFlag K n (Fin n → K),
        Q₁ = MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F₁) ∧
      (∃ F₂ : CompleteFlag K n (Fin n → K), Q₂ = MulAction.orbit (shiftedBorel K i) F₂) ∧
      (Q₁ ∩ Q₂).Nonempty := by rfl
/-- Subtype of geometric $i$-Shareshian pairs. -/
abbrev GeometricShareshianPair (i : Fin n) :=
  {p : Set (CompleteFlag K n (Fin n → K)) × Set (CompleteFlag K n (Fin n → K)) //
    IsGeometricShareshianPair K i p.1 p.2}
/-- Remark `\label{r:geoshar}`: bijection $S_i \backslash \mathrm{Fl}_n(K^n) \simeq
\mathrm{GeometricShareshianPair}\,K\,i$. -/
noncomputable def stabOrbitEquivGeometricShareshianPair (i : Fin n) :
    MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K)) ≃
      GeometricShareshianPair K i where
  toFun := Quotient.lift
    (fun F ↦ ⟨(MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F,
        MulAction.orbit (shiftedBorel K i) F),
      ⟨⟨F, rfl⟩, ⟨F, rfl⟩, F, MulAction.mem_orbit_self F, MulAction.mem_orbit_self F⟩⟩)
    fun _ _ ⟨s, hs⟩ ↦ Subtype.ext <| Prod.ext
      (MulAction.orbit_eq_iff.2 ⟨⟨s.1, mem_borel_of_mem_stab K s.2⟩, hs⟩)
      (MulAction.orbit_eq_iff.2 ⟨⟨s.1, mem_shiftedBorel_of_mem_stab K s.2⟩, hs⟩)
  invFun p := Quotient.mk'' (Classical.choose p.2.2.2)
  left_inv q := Quotient.inductionOn' q fun F ↦ by
    have hne : (MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F ∩
        MulAction.orbit (shiftedBorel K i) F).Nonempty :=
      ⟨F, MulAction.mem_orbit_self F, MulAction.mem_orbit_self F⟩
    have hmem : Classical.choose hne ∈ MulAction.orbit (borelLineStab K i) F := by
      rw [stabOrbit_eq_borelOrbit_inter_shiftedBorelOrbit]; exact Classical.choose_spec hne
    exact Quotient.sound' hmem
  right_inv p := by
    have hmem := Classical.choose_spec p.2.2.2
    obtain ⟨F₁, hQ₁⟩ := p.2.1; obtain ⟨F₂, hQ₂⟩ := p.2.2.1
    exact Subtype.ext (Prod.ext ((MulAction.orbit_eq_iff.2 (hQ₁ ▸ hmem.1)).trans hQ₁.symm)
      ((MulAction.orbit_eq_iff.2 (hQ₂ ▸ hmem.2)).trans hQ₂.symm))
/-- Evaluation of `stabOrbitEquivGeometricShareshianPair` on $S_i \cdot F$. -/
@[simp, grind =]
theorem stabOrbitEquivGeometricShareshianPair_mk (i : Fin n) (F : CompleteFlag K n (Fin n → K)) :
    (stabOrbitEquivGeometricShareshianPair K i (Quotient.mk'' F) :
        Set (CompleteFlag K n (Fin n → K)) × Set (CompleteFlag K n (Fin n → K))) =
      (MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F,
        MulAction.orbit (shiftedBorel K i) F) := by rfl
/-- Inverse compatibility: the $S_i$-orbit assigned to $(Q_B, Q_{B^i})$ equals
$Q_B \cap Q_{B^i}$. -/
theorem stabOrbit_of_stabOrbitEquivGeometricShareshianPair_symm {i : Fin n}
    (p : GeometricShareshianPair K i) (F : CompleteFlag K n (Fin n → K))
    (hF : (stabOrbitEquivGeometricShareshianPair K i).symm p = Quotient.mk'' F) :
    MulAction.orbit (borelLineStab K i) F = p.1.1 ∩ p.1.2 := by
  have hp := congrArg (fun x ↦ (stabOrbitEquivGeometricShareshianPair K i x :
      Set (CompleteFlag K n (Fin n → K)) × Set (CompleteFlag K n (Fin n → K)))) hF
  rw [(stabOrbitEquivGeometricShareshianPair K i).apply_symm_apply,
    stabOrbitEquivGeometricShareshianPair_mk] at hp
  rw [stabOrbit_eq_borelOrbit_inter_shiftedBorelOrbit, congrArg Prod.fst hp, congrArg Prod.snd hp]
end GeometricShareshianPairs

/-! ### The $i$-Shareshian map and $i$-Shareshian pairs (`\label{d:SHmap}`--`\label{p:Shpairs}`) -/

section ShareshianMapAndPairs
section WithField
variable (K : Type*) [Field K] {n : ℕ}

/-- Definition `\label{d:SHmap}` and `\label{eq:Shmap}`: $\mathrm{Sh}_i(S_i \cdot \mathcal{F}) =
(w_{\mathcal{F}}, \tau_{\Delta_{\mathcal{F}}} w_{\mathcal{F}} \sigma_i^{-1})$. -/
noncomputable def shareshianMap (i : Fin n)
    (q : MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) :
    Equiv.Perm (Fin n) × Equiv.Perm (Fin n) :=
  (((magyarStabOrbQuot K i).symm q).1.perm,
    deltaCycle i ((magyarStabOrbQuot K i).symm q).1.subset
      ((magyarStabOrbQuot K i).symm q).1.nonempty ((magyarStabOrbQuot K i).symm q).2 *
    ((magyarStabOrbQuot K i).symm q).1.perm * (iCycle i)⁻¹)
/-- Definitional unfolding of `shareshianMap`. -/
theorem shareshianMap_def (i : Fin n)
    (q : MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) :
    shareshianMap K i q = (((magyarStabOrbQuot K i).symm q).1.perm,
      deltaCycle i ((magyarStabOrbQuot K i).symm q).1.subset
        ((magyarStabOrbQuot K i).symm q).1.nonempty ((magyarStabOrbQuot K i).symm q).2 *
      ((magyarStabOrbQuot K i).symm q).1.perm * (iCycle i)⁻¹) := by rfl
private lemma decoratedPerm_stdFlag_symm {i : Fin n}
    (q : MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) :
    decoratedPermOfStdFlag K i ((stdFlagEquivStabOrb K i).symm q) =
      (magyarStabOrbQuot K i).symm q := by
  have hs : (stdFlagEquivStabOrb K i).symm q =
      decoratedPermAtEquivStdFlag K i ((magyarStabOrbQuot K i).symm q) :=
    (Equiv.symm_apply_eq _).2 ((stdFlagEquivStabOrb_decoratedPermAtEquivStdFlag K i _).trans
      ((magyarStabOrbQuot K i).apply_symm_apply q)).symm
  rw [hs, ← decoratedPermAtEquivStdFlag_symm_apply K i, Equiv.symm_apply_apply]
/-- Evaluation of `shareshianMap` on `magyarStabOrbQuot`. -/
theorem shareshianMap_magyarStabOrbQuot (i : Fin n) (p : DecoratedPermAt n i) :
    shareshianMap K i (magyarStabOrbQuot K i p) =
      (p.1.perm, deltaCycle i p.1.subset p.1.nonempty p.2 * p.1.perm * (iCycle i)⁻¹) := by
  rw [shareshianMap_def, Equiv.symm_apply_apply]
/-- Evaluation of `shareshianMap` on an $i$-standard flag `F : StandardFlag K i`. -/
@[simp, grind =]
theorem shareshianMap_stdFlag {i : Fin n} (F : StandardFlag K i) :
    shareshianMap K i (Quotient.mk'' F.1) = ((decoratedPermOfStdFlag K i F).1.perm,
      deltaCycle i F.delta F.delta_nonempty F.delta_max' *
        (decoratedPermOfStdFlag K i F).1.perm * (iCycle i)⁻¹) := by
  have hm : (magyarStabOrbQuot K i).symm (Quotient.mk'' F.1) = decoratedPermOfStdFlag K i F := by
    rw [← decoratedPerm_stdFlag_symm K, ← stdFlagEquivStabOrb_apply K i F, Equiv.symm_apply_apply]
  rw [shareshianMap_def, hm,
    deltaCycle_congr _ F.delta_nonempty _ F.delta_max' (decoratedPermOfStdFlag_subset K i F)]
private lemma stdFlag_mem_stabOrbit {i : Fin n} (F : CompleteFlag K n (Fin n → K)) :
    F ∈ MulAction.orbit (borelLineStab K i) ((stdFlagEquivStabOrb K i).symm (Quotient.mk'' F)).1 :=
  MulAction.mem_orbit_symm.1 (Quotient.exact'
    ((stdFlagEquivStabOrb_apply K i _).symm.trans ((stdFlagEquivStabOrb K i).apply_symm_apply _)))
/-- First coordinate $w$ of $\mathrm{Sh}_i(S_i \cdot F)$ satisfies $F \in B \cdot (w \cdot
\mathcal{E})$. -/
theorem shareshianMap_mem_borelOrbit (i : Fin n) (F : CompleteFlag K n (Fin n → K)) :
    F ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
      (TauCeti.permutationGL (k := K) (shareshianMap K i (Quotient.mk'' F)).1 •
        stdCompleteFlag K n) := by
  let Fs : StandardFlag K i := (stdFlagEquivStabOrb K i).symm (Quotient.mk'' F)
  have hFB := orbit_stab_subset_borel K (stdFlag_mem_stabOrbit K (i := i) F)
  rw [shareshianMap_def, ← decoratedPerm_stdFlag_symm K (Quotient.mk'' F), ← tildeFlag_def]
  exact MulAction.mem_orbit_symm.1 (MulAction.orbit_eq_iff.2 hFB ▸ tildeFlag_mem_borelOrbit K Fs)
/-- Second coordinate $u^i$ of $\mathrm{Sh}_i(S_i \cdot F)$ satisfies $F \in B^i \cdot (u^i \cdot
\mathcal{E}^i)$. -/
theorem shareshianMap_mem_shiftedBorelOrbit (i : Fin n) (F : CompleteFlag K n (Fin n → K)) :
    F ∈ MulAction.orbit (shiftedBorel K i)
      (TauCeti.permutationGL (k := K) (shareshianMap K i (Quotient.mk'' F)).2 •
        shiftedStdFlag K i) := by
  let Fs : StandardFlag K i := (stdFlagEquivStabOrb K i).symm (Quotient.mk'' F)
  have hFBi := orbit_stab_subset_shiftedBorel K (stdFlag_mem_stabOrbit K (i := i) F)
  have hflag : TauCeti.permutationGL (k := K) (shareshianMap K i (Quotient.mk'' F)).2 •
      shiftedStdFlag K i = shiftedFlag K Fs := by
    rw [shareshianMap_def, shiftedStdFlag_def, ← mul_smul, ← map_mul, shiftedFlag_def]
    congr 2; rw [← decoratedPerm_stdFlag_symm K (Quotient.mk'' F)]; dsimp only [Fs]; group
  rw [hflag]
  exact MulAction.mem_orbit_symm.1
    (MulAction.orbit_eq_iff.2 hFBi ▸ shiftedFlag_mem_shiftedBorelOrbit K Fs)
/-- Injectivity of `shareshianMap K i`. -/
theorem shareshianMap_injective (i : Fin n) : Function.Injective (shareshianMap K i) := by
  intro q₁ q₂ heq
  induction q₁ using Quotient.inductionOn' with | h F₁ =>
  induction q₂ using Quotient.inductionOn' with | h F₂ =>
  have hB := MulAction.orbit_eq_iff.2 (shareshianMap_mem_borelOrbit K i F₂) ▸
    heq ▸ shareshianMap_mem_borelOrbit K i F₁
  have hBi := MulAction.orbit_eq_iff.2 (shareshianMap_mem_shiftedBorelOrbit K i F₂) ▸
    heq ▸ shareshianMap_mem_shiftedBorelOrbit K i F₁
  have hmem : F₁ ∈ MulAction.orbit (borelLineStab K i) F₂ := by
    rw [stabOrbit_eq_borelOrbit_inter_shiftedBorelOrbit]; exact ⟨hB, hBi⟩
  exact Quotient.sound' hmem
private lemma mem_range_shareshianMap_iff_decorated (i : Fin n) (w y : Equiv.Perm (Fin n)) :
    (∃ q : MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K)),
        shareshianMap K i q = (w, y)) ↔
      ∃ (Δ : Finset (Fin n)) (hΔ : Δ.Nonempty) (hmax : Δ.max' hΔ = i),
        y = deltaCycle i Δ hΔ hmax * w * (iCycle i)⁻¹ ∧ StrictAntiOn (⇑w⁻¹) (Δ : Set (Fin n)) := by
  constructor
  · rintro ⟨q, hq⟩; let p : DecoratedPermAt n i := (magyarStabOrbQuot K i).symm q
    rw [← (magyarStabOrbQuot K i).apply_symm_apply q, shareshianMap_magyarStabOrbQuot,
      Prod.ext_iff] at hq; dsimp only at hq
    exact ⟨p.1.subset, p.1.nonempty, p.2, hq.1 ▸ hq.2.symm, hq.1 ▸ p.1.strictAntiOn⟩
  · rintro ⟨Δ, hΔ, hmax, rfl, hanti⟩
    exact ⟨magyarStabOrbQuot K i ⟨DecoratedPerm.mk w Δ hΔ hanti, hmax⟩,
      shareshianMap_magyarStabOrbQuot K i _⟩
end WithField

/-- Notation `\label{d:Shpair}`: $(w, y)$ is an *$i$-Shareshian pair* if in the image of
$\mathrm{Sh}_i$. -/
def IsShareshianPair {n : ℕ} (i : Fin n) (w y : Equiv.Perm (Fin n)) : Prop :=
  ∃ q : MulAction.orbitRel.Quotient (borelLineStab ℚ i) (CompleteFlag ℚ n (Fin n → ℚ)),
    shareshianMap ℚ i q = (w, y)
/-- Definitional unfolding of `IsShareshianPair`. -/
theorem isShareshianPair_def {n : ℕ} (i : Fin n) (w y : Equiv.Perm (Fin n)) :
    IsShareshianPair i w y ↔
      ∃ q : MulAction.orbitRel.Quotient (borelLineStab ℚ i) (CompleteFlag ℚ n (Fin n → ℚ)),
        shareshianMap ℚ i q = (w, y) := by rfl
/-- Notation `\label{d:Shpair}`: the subtype $\mathcal{S}p_i$ of all $i$-Shareshian pairs. -/
abbrev ShareshianPair (n : ℕ) (i : Fin n) : Type :=
  {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // IsShareshianPair i p.1 p.2}
/-- Over any field $K$, the range of `shareshianMap K i` equals `IsShareshianPair i`. -/
theorem mem_range_shareshianMap_iff (K : Type*) [Field K] {n : ℕ} (i : Fin n)
    (w y : Equiv.Perm (Fin n)) :
    (∃ q : MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K)),
        shareshianMap K i q = (w, y)) ↔ IsShareshianPair i w y := by
  rw [mem_range_shareshianMap_iff_decorated K, isShareshianPair_def,
    ← mem_range_shareshianMap_iff_decorated ℚ]
/-- Proposition `\label{p:Shpairs}`: $(w, y)$ is an $i$-Shareshian pair iff
$y = \tau_\Delta w \sigma_i^{-1}$ for some nonempty $\Delta \subseteq \mathrm{Fin}\,n$ with
$\max(\Delta) = i$ on which $w^{-1}$ is strictly decreasing. -/
theorem isShareshianPair_iff {n : ℕ} (i : Fin n) (w y : Equiv.Perm (Fin n)) :
    IsShareshianPair i w y ↔
      ∃ (Δ : Finset (Fin n)) (hΔ : Δ.Nonempty) (hmax : Δ.max' hΔ = i),
        y = deltaCycle i Δ hΔ hmax * w * (iCycle i)⁻¹ ∧ StrictAntiOn (⇑w⁻¹) (Δ : Set (Fin n)) :=
  mem_range_shareshianMap_iff_decorated ℚ i w y
/-- Remark `\label{r:starandtildeflags}`: $(w, u^i)$ is $i$-Shareshian iff
$(B \cdot (w \cdot \mathcal{E})) \cap (B^i \cdot (u^i \cdot \mathcal{E}^i)) \ne \emptyset$. -/
theorem isShareshianPair_iff_inter_nonempty (K : Type*) [Field K] {n : ℕ} (i : Fin n)
    (w y : Equiv.Perm (Fin n)) : IsShareshianPair i w y ↔
      (MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
          (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) ∩
        MulAction.orbit (shiftedBorel K i)
          (TauCeti.permutationGL (k := K) y • shiftedStdFlag K i)).Nonempty := by
  rw [← mem_range_shareshianMap_iff K]
  refine ⟨fun ⟨q, hq⟩ ↦ Quotient.inductionOn' q (fun F hq ↦
      ⟨F, by have h1 := shareshianMap_mem_borelOrbit K i F; rwa [hq] at h1,
        by have h2 := shareshianMap_mem_shiftedBorelOrbit K i F; rwa [hq] at h2⟩) hq,
    fun ⟨F, hFB, hFBi⟩ ↦ ⟨Quotient.mk'' F, Prod.ext ?_ ?_⟩⟩
  · exact (permFlag_eq_of_mem_borelOrbit (MulAction.orbit_eq_iff.2
      (shareshianMap_mem_borelOrbit K i F) ▸ MulAction.mem_orbit_symm.1 hFB)).symm
  · have hsame := MulAction.orbit_eq_iff.2 hFBi ▸
      MulAction.mem_orbit_symm.1 (shareshianMap_mem_shiftedBorelOrbit K i F)
    rw [shiftedStdFlag_def, ← mul_smul, ← map_mul, ← mul_smul, ← map_mul] at hsame
    exact mul_right_cancel (permFlag_eq_of_mem_shiftedBorelOrbit hsame)
/-- Corollary `\label{c:Shpair}`: bijection $\mathrm{Sh}_i : S_i \backslash \mathrm{Fl}_n(K^n)
\xrightarrow{\sim} \mathcal{S}p_i$. -/
noncomputable def shareshianMapEquiv (K : Type*) [Field K] {n : ℕ} (i : Fin n) :
    MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K)) ≃
      ShareshianPair n i :=
  Equiv.ofBijective
    (fun q ↦ ⟨shareshianMap K i q, (mem_range_shareshianMap_iff K i _ _).1 ⟨q, rfl⟩⟩)
    ⟨fun _ _ h ↦ shareshianMap_injective K i (congrArg Subtype.val h),
     fun ⟨⟨w, y⟩, h⟩ ↦ let ⟨q, hq⟩ := (mem_range_shareshianMap_iff K i w y).2 h
       ⟨q, Subtype.ext hq⟩⟩
/-- Evaluation of `shareshianMapEquiv`. -/
@[simp, grind =]
theorem coe_shareshianMapEquiv_apply (K : Type*) [Field K] {n : ℕ} (i : Fin n)
    (q : MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) :
    (shareshianMapEquiv K i q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) =
      shareshianMap K i q := by rfl
end ShareshianMapAndPairs

/-! ### Recovery, compatibility, and standardized pairs -/

section CompatibilityAndStandardizedPairs
/-- Equation `\label{eq:differentparams}`: $\widehat{\Sigma}_n(i) \simeq \mathcal{S}p_i$ sending
$(w, \Delta) \mapsto (w, \tau_\Delta w \sigma_i^{-1})$. -/
noncomputable def decoratedPermAtEquivShareshianPair (n : ℕ) (i : Fin n) :
    DecoratedPermAt n i ≃ ShareshianPair n i :=
  (magyarStabOrbQuot ℚ i).trans (shareshianMapEquiv ℚ i)
/-- Explicit formula for `decoratedPermAtEquivShareshianPair`. -/
@[simp, grind =]
theorem coe_decoratedPermAtEquivShareshianPair_apply {n : ℕ} {i : Fin n} (p : DecoratedPermAt n i) :
    (decoratedPermAtEquivShareshianPair n i p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) =
      (p.1.perm, deltaCycle i p.1.subset p.1.nonempty p.2 * p.1.perm * (iCycle i)⁻¹) := by
  rw [decoratedPermAtEquivShareshianPair, Equiv.trans_apply, coe_shareshianMapEquiv_apply,
    shareshianMap_magyarStabOrbQuot]
/-- Definition `\label{d:standardizedpair}`: $(w, u)$ is an *$i$-standardized Shareshian pair*. -/
def IsStandardizedShareshianPair {n : ℕ} (i : Fin n) (w u : Equiv.Perm (Fin n)) : Prop :=
  ∃ q : MulAction.orbitRel.Quotient (borelLineStab ℚ i) (CompleteFlag ℚ n (Fin n → ℚ)),
    ((shareshianMap ℚ i q).1, (iCycle i)⁻¹ * (shareshianMap ℚ i q).2 * iCycle i) = (w, u)
/-- Pair $(w, u)$ is $i$-standardized Shareshian iff $(w, \sigma_i u \sigma_i^{-1})$ is
$i$-Shareshian. -/
theorem isStandardizedShareshianPair_iff_isShareshianPair {n : ℕ} (i : Fin n)
    (w u : Equiv.Perm (Fin n)) :
    IsStandardizedShareshianPair i w u ↔ IsShareshianPair i w (iCycle i * u * (iCycle i)⁻¹) :=
  ⟨fun ⟨q, hq⟩ ↦ by
      rw [Prod.ext_iff] at hq; dsimp only at hq
      exact ⟨q, Prod.ext hq.1 (by rw [← hq.2]; group)⟩,
   fun ⟨q, hq⟩ ↦ ⟨q, by rw [hq]; dsimp only; group⟩⟩
/-- Characterization of $i$-standardized Shareshian pairs. -/
theorem isStandardizedShareshianPair_iff {n : ℕ} (i : Fin n) (w u : Equiv.Perm (Fin n)) :
    IsStandardizedShareshianPair i w u ↔
      ∃ (Δ : Finset (Fin n)) (hΔ : Δ.Nonempty) (hmax : Δ.max' hΔ = i),
        u = (iCycle i)⁻¹ * deltaCycle i Δ hΔ hmax * w ∧
          StrictAntiOn (⇑w⁻¹) (Δ : Set (Fin n)) := by
  rw [isStandardizedShareshianPair_iff_isShareshianPair, isShareshianPair_iff]
  refine exists₃_congr fun Δ hΔ hmax ↦ and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [mul_assoc] using congrArg (fun x ↦ (iCycle i)⁻¹ * x * iCycle i) h
  · rw [h]; group
/-- Subtype of all $i$-standardized Shareshian pairs. -/
abbrev StandardizedShareshianPair (n : ℕ) (i : Fin n) : Type :=
  {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // IsStandardizedShareshianPair i p.1 p.2}
/-- Canonical bijection between $i$-Shareshian pairs and $i$-standardized Shareshian pairs. -/
def shareshianPairEquivStandardizedShareshianPair (n : ℕ) (i : Fin n) :
    ShareshianPair n i ≃ StandardizedShareshianPair n i where
  toFun p := ⟨(p.1.1, (iCycle i)⁻¹ * p.1.2 * iCycle i),
    (isStandardizedShareshianPair_iff_isShareshianPair i p.1.1 _).2
      (by simpa [mul_assoc] using p.2)⟩
  invFun p := ⟨(p.1.1, iCycle i * p.1.2 * (iCycle i)⁻¹),
    (isStandardizedShareshianPair_iff_isShareshianPair i p.1.1 p.1.2).1 p.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl (by dsimp only; group))
  right_inv p := Subtype.ext (Prod.ext rfl (by dsimp only; group))

section CompatWithField
variable (K : Type*) [Field K] {n : ℕ}

/-- Remark `\label{r:whatisdelta}`: recovery $u^i \sigma_i w^{-1} = \tau_{\Delta_{\mathcal{F}}}$
from $\mathrm{Sh}_i(S_i \cdot \mathcal{F}) = (w, u^i)$. -/
theorem deltaCycle_recover {i : Fin n} (F : StandardFlag K i) :
    (shareshianMap K i (Quotient.mk'' F.1)).2 * iCycle i *
        (shareshianMap K i (Quotient.mk'' F.1)).1⁻¹ =
      deltaCycle i F.delta F.delta_nonempty F.delta_max' := by
  rw [shareshianMap_stdFlag]; group
/-- Equation `\label{eq:differentparams}`: bijection `StandardFlag K i ≃ ShareshianPair n i`. -/
noncomputable def stdFlagEquivShareshianPair (i : Fin n) : StandardFlag K i ≃ ShareshianPair n i :=
  (stdFlagEquivStabOrb K i).trans (shareshianMapEquiv K i)
/-- Explicit evaluation of `stdFlagEquivShareshianPair`. -/
@[simp, grind =]
theorem coe_stdFlagEquivShareshianPair_apply {i : Fin n} (F : StandardFlag K i) :
    (stdFlagEquivShareshianPair K i F : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) =
      shareshianMap K i (Quotient.mk'' F.1) := by
  rw [stdFlagEquivShareshianPair, Equiv.trans_apply, coe_shareshianMapEquiv_apply,
    stdFlagEquivStabOrb_apply]
/-- Compatibility with `magyarStabOrbQuot`.
-/
theorem shareshianMapEquiv_magyarStabOrbQuot (i : Fin n) (p : DecoratedPermAt n i) :
    shareshianMapEquiv K i (magyarStabOrbQuot K i p) = decoratedPermAtEquivShareshianPair n i p :=
  Subtype.ext (by rw [coe_shareshianMapEquiv_apply, shareshianMap_magyarStabOrbQuot,
    coe_decoratedPermAtEquivShareshianPair_apply])
/-- Compatibility with `decoratedPermAtEquivStdFlag`. -/
theorem stdFlagEquivShareshianPair_decoratedPermAtEquivStdFlag (i : Fin n)
    (p : DecoratedPermAt n i) : stdFlagEquivShareshianPair K i
      (decoratedPermAtEquivStdFlag K i p) = decoratedPermAtEquivShareshianPair n i p := by
  rw [stdFlagEquivShareshianPair, Equiv.trans_apply,
    stdFlagEquivStabOrb_decoratedPermAtEquivStdFlag, shareshianMapEquiv_magyarStabOrbQuot]
/-- Compatibility with `stdFlagEquivStabOrb`. -/
theorem shareshianMapEquiv_stdFlagEquivStabOrb {i : Fin n} (F : StandardFlag K i) :
    shareshianMapEquiv K i (stdFlagEquivStabOrb K i F) = stdFlagEquivShareshianPair K i F := by rfl
/-- Definition `\label{d:standardizedpair}`: $\widetilde{\mathrm{Sh}}_i(Q) =
(w, \sigma_i^{-1} u^i \sigma_i)$. -/
noncomputable def standardizedShareshianMap (i : Fin n)
    (q : MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) :
    Equiv.Perm (Fin n) × Equiv.Perm (Fin n) :=
  ((shareshianMap K i q).1, (iCycle i)⁻¹ * (shareshianMap K i q).2 * iCycle i)
/-- Definitional unfolding of `standardizedShareshianMap`. -/
theorem standardizedShareshianMap_def (i : Fin n)
    (q : MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) :
    standardizedShareshianMap K i q =
      ((shareshianMap K i q).1, (iCycle i)⁻¹ * (shareshianMap K i q).2 * iCycle i) := by rfl
/-- Bijection $\widetilde{\mathrm{Sh}}_i : S_i \backslash \mathrm{Fl}_n(K^n) \xrightarrow{\sim}
\mathrm{StandardizedShareshianPair}\,n\,i$. -/
noncomputable def standardizedShareshianMapEquiv (i : Fin n) :
    MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K)) ≃
      StandardizedShareshianPair n i :=
  (shareshianMapEquiv K i).trans (shareshianPairEquivStandardizedShareshianPair n i)
/-- Evaluation of `standardizedShareshianMapEquiv`. -/
@[simp, grind =]
theorem coe_standardizedShareshianMapEquiv_apply (i : Fin n)
    (q : MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) :
    (standardizedShareshianMapEquiv K i q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) =
      standardizedShareshianMap K i q := by rfl
end CompatWithField
end CompatibilityAndStandardizedPairs

end Papers.arxiv_2502_10912
