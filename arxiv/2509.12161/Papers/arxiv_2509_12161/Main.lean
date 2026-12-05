module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bishop, Eduard Schesler, "A branch
   group with unsolvable conjugacy problem", arXiv:2509.12161, https://arxiv.org/abs/2509.12161v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12161.Defs
public import Papers.arxiv_2509_12161.TildeAut
public import Papers.arxiv_2509_12161.BranchStructure
public import Papers.arxiv_2509_12161.Conjugacy
public import PaperLib.Computability.EffectiveAlgebra.Conjugacy
public import PaperLib.Computability.EffectiveAlgebra.ResiduallyFinite
public import PaperLib.Computability.EffectiveAlgebra.Miller

import Papers.arxiv_2509_12161.ComputableChain
import Papers.arxiv_2509_12161.EffectiveResFin

/-!
# Main Theorems, Boone--Higman Reduction, and Non-Vacuity Witnesses (`arXiv:2509.12161v2`)

Formalizes Section 1 ("Introduction") and end-of-Section 6 deductions of Alex Bishop and
Eduard Schesler, *A branch group with unsolvable conjugacy problem* (`arXiv:2509.12161v2`),
together with intended-domain witnesses and a counterexample witnessing a proof-step discrepancy
in `\label{lem:effectiveness-via-stabilizer-quotients}`.

1. **Main Embedding Theorem**: `main_embedding_theorem`,
   embedding any finitely generated residually finite group `G` via a Frattini embedding into a
   finitely generated branch group `Γ`, preserving recursive presentability and $\mathrm{EFRF}^+$
   when `G` has both properties. (The formalization requires no `[Infinite G]` assumption, matching
   the statement of `\label{thm:main-embedding-intro}` unconditionally even for finite `G`.)
2. **Main Existence Theorem**:
   `main_existence_branch_unsolvable_conjugacy`, constructing finitely generated branch groups
   with solvable word problem and unsolvable conjugacy problem from Miller's group.
3. **Boone--Higman Reduction**:
   `boone_higman_of_branch_isEFRFPlus`, proving that `Group.BooneHigmanConjectureFor` for
   $\mathrm{EFRF}^+$ branch groups implies `Group.BooneHigmanConjectureFor` for all
   $\mathrm{EFRF}^+$ groups.
4. **Open Question**: Section 1 also poses the open problem whether
   every finitely generated residually finite group with solvable word problem embeds into a
   finitely generated branch group with solvable word problem; as an open problem, it is not
   asserted here.
5. **Intended-domain witnesses & proof-step counterexample**: concrete non-degenerate witnesses on
   `Multiplicative ℤ` (`dyadicChain`) and `Group.MillerGroup 0 0 Fin.elim0`, plus the explicit
   level-1 stabilizer counterexample `tildeAut_mem_levelStabilizer_one_and_actions_ne_one` to the
   proof step in `arxiv_v2.tex` lines 997--1021.

All results are proved under standard Lean axioms.

## Source correspondence

- `arxiv_v2.tex` (`arXiv:2509.12161v2`), Section 1 & Section 6:
  - Theorem A: `main_existence_branch_unsolvable_conjugacy`
  - Theorem B: `main_embedding_theorem`
  - Corollary 1.1: `boone_higman_of_branch_isEFRFPlus`
  - Question 1: noted as an open question (unasserted)

## Formalization Notes

- `arxiv_v2.tex` (`arXiv:2509.12161v2`), proof of
  `\label{lem:effectiveness-via-stabilizer-quotients}` (lines 997--1021): the statement itself
  holds and is proved in `EffectiveResFin.lean`, but the source proof's deduction
  $\widetilde{(g,\sigma)}^{[\ell]} \in \mathrm{St}_{\Gamma_\ell}(\ell) \implies
  \varphi_k(g) = \mathrm{id},\ \psi_k(\sigma) = \mathrm{id}$ for $\ell < k \le 2\ell$ fails at
  $k = \ell + 1$ (and vacuously yields no constraints when $\ell = 1$), witnessed explicitly on
  `dyadicChain` by `tildeAut_mem_levelStabilizer_one_and_actions_ne_one` and universally by
  `tildeAut_mem_levelStabilizer_one_and_psiAction_ne_one`.
-/

namespace Papers.arxiv_2509_12161

public section

open PaperLib

universe u

/-! ### 1. Main Embedding Theorem -/

/-- **Main Embedding Theorem:** for every finitely generated
residually finite group `G`, there exists a finitely generated branch group `Γ` and a Frattini
embedding `ι : G →* Γ`. Moreover, if `G` is recursively presented and $\mathrm{EFRF}^+$, then `Γ`
is recursively presented and $\mathrm{EFRF}^+$ as well. -/
theorem main_embedding_theorem (G : Type u) [Group G] [Group.FG G] [Group.ResiduallyFinite G] :
    ∃ (Γ : Type u) (_ : Group Γ) (ι : G →* Γ),
      Group.FG Γ ∧ Group.IsBranchGroup Γ ∧ Group.IsFrattiniEmbedding ι ∧
        (Group.IsRecursivelyPresented G → Group.IsEFRFPlus G →
          Group.IsRecursivelyPresented Γ ∧ Group.IsEFRFPlus Γ) := by
  by_cases h : Group.IsRecursivelyPresented G ∧ Group.IsEFRFPlus G
  · obtain ⟨N, hEΓ, hRΓ, hFrat, hFGΓ, hBrΓ⟩ :=
      exists_computable_branch_isEFRFPlus_isRecursivelyPresented h.2 h.1
    exact ⟨Gamma N 0, inferInstance, gammaEmbed N 0, hFGΓ, hBrΓ, hFrat, fun _ _ ↦ ⟨hRΓ, hEΓ⟩⟩
  · let N : ResidualChain G := ResidualChain.ofResiduallyFinite G
    refine ⟨Gamma N 0, inferInstance, gammaEmbed N 0, fg_Gamma N 0, isBranchGroup_Gamma N 0,
      fratiniEmbedding_tildeAut N 0, ?_⟩
    intro hR hE
    exact absurd ⟨hR, hE⟩ h

/-! ### 2. Main Existence Theorem -/

/-- **Main Existence Theorem:** there exists a finitely
generated branch group with solvable word problem and unsolvable conjugacy problem. -/
theorem main_existence_branch_unsolvable_conjugacy :
    ∃ (Γ : Type u) (_ : Group Γ),
      Group.FG Γ ∧ Group.IsBranchGroup Γ ∧
        Group.HasSolvableWordProblem Γ ∧ ¬ Group.HasSolvableConjugacyProblem Γ := by
  obtain ⟨H, _, _, _, _, hE_H, hR_H, _, hCP_H⟩ :=
    Group.exists_isFinitelyPresented_isEFRFPlus_solvableWP_unsolvableCP
  let e : ULift.{u} H ≃* H := MulEquiv.ulift
  have hE' : Group.IsEFRFPlus (ULift.{u} H) := e.isEFRFPlus_iff.mpr hE_H
  have hR' : Group.IsRecursivelyPresented (ULift.{u} H) := e.isRecursivelyPresented_iff.mpr hR_H
  have hFG' : Group.FG (ULift.{u} H) := hE'.fg
  have hRF' : Group.ResiduallyFinite (ULift.{u} H) := hE'.residuallyFinite
  have hCP' : ¬ Group.HasSolvableConjugacyProblem (ULift.{u} H) :=
    fun hc ↦ hCP_H (e.hasSolvableConjugacyProblem_iff.mp hc)
  obtain ⟨Γ, _, ι, hFGΓ, hBrΓ, hFrat, hpres⟩ := main_embedding_theorem (ULift.{u} H)
  obtain ⟨hRΓ, hEΓ⟩ := hpres hR' hE'
  have hWPΓ : Group.HasSolvableWordProblem Γ :=
    hEΓ.hasSolvableWordProblem_of_isRecursivelyPresented hRΓ
  have hCPΓ : ¬ Group.HasSolvableConjugacyProblem Γ :=
    fun hc ↦ hCP' (hFrat.hasSolvableConjugacyProblem hc)
  exact ⟨Γ, inferInstance, hFGΓ, hBrΓ, hWPΓ, hCPΓ⟩

/-! ### 3. Boone--Higman Reduction -/

/-- **Boone--Higman Reduction:** if the Boone--Higman conjecture
holds for the class of branch groups with $\mathrm{EFRF}^+$, then it holds for every group with
$\mathrm{EFRF}^+$. -/
theorem boone_higman_of_branch_isEFRFPlus
    (h : Group.BooneHigmanConjectureFor.{u}
      (fun G _ ↦ Group.IsBranchGroup G ∧ Group.IsEFRFPlus G)) :
    Group.BooneHigmanConjectureFor.{u} (fun G _ ↦ Group.IsEFRFPlus G) := by
  refine Group.booneHigmanConjectureFor_iff_imp.mpr fun G _ hE hFG hWP ↦ ?_
  have hRF : Group.ResiduallyFinite G := hE.residuallyFinite
  have hR : Group.IsRecursivelyPresented G := hWP.isRecursivelyPresented
  obtain ⟨Γ, _, ι, _, hBrΓ, hFrat, hpres⟩ := main_embedding_theorem G
  obtain ⟨hRΓ, hEΓ⟩ := hpres hR hE
  have hWPΓ : Group.HasSolvableWordProblem Γ :=
    hEΓ.hasSolvableWordProblem_of_isRecursivelyPresented hRΓ
  obtain ⟨H, _, _, _, κ, hκ⟩ := h.exists_fp_simple_embedding ⟨hBrΓ, hEΓ⟩ hWPΓ
  exact ⟨H, inferInstance, inferInstance, inferInstance, κ.comp ι, hκ.comp hFrat.injective⟩

/-! ### 4. Intended-Domain Witnesses and Proof-Step Counterexample -/

private noncomputable def dyadicModHom (n : ℕ) :
    Multiplicative ℤ →* Multiplicative (ZMod (2 ^ (n + 2))) where
  toFun g := Multiplicative.ofAdd ((Multiplicative.toAdd g : ℤ) : ZMod (2 ^ (n + 2)))
  map_one' := by simp
  map_mul' a b := by simp [toAdd_mul, Int.cast_add]

private lemma mem_dyadicModHom_ker_iff (n : ℕ) (g : Multiplicative ℤ) :
    g ∈ (dyadicModHom n).ker ↔
      g ∈ Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℤ) ^ (n + 2))) := by
  rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
  change Multiplicative.ofAdd ((Multiplicative.toAdd g : ℤ) : ZMod (2 ^ (n + 2))) = 1 ↔ _
  rw [ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply Multiplicative.toAdd.injective
    simp only [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, hk]
    push_cast
    ring
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hadd := congrArg Multiplicative.toAdd hk
    simp only [toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at hadd
    push_cast
    linarith

/-- Concrete dyadic residual chain `N_n = ⟨2^(n+2)⟩` in `Multiplicative ℤ`. -/
noncomputable def dyadicChain : ResidualChain (Multiplicative ℤ) where
  N n := Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℤ) ^ (n + 2)))
  antitone' n := by
    rw [Subgroup.zpowers_le, Subgroup.mem_zpowers_iff]
    refine ⟨2, ?_⟩
    apply Multiplicative.toAdd.injective
    simp only [toAdd_zpow, toAdd_ofAdd, smul_eq_mul]
    ring
  normal' n := ⟨fun x hx y ↦ by rw [mul_comm y x, mul_assoc, mul_inv_cancel, mul_one]; exact hx⟩
  finiteIndex n := by
    have : NeZero (2 ^ (n + 2)) := ⟨pow_ne_zero (n + 2) (by decide)⟩
    have hker : (dyadicModHom n).ker =
        Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℤ) ^ (n + 2))) := by
      ext g
      exact mem_dyadicModHom_ker_iff n g
    rw [← hker]
    exact Subgroup.finiteIndex_ker (dyadicModHom n)
  iInf_eq_bot' := by
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    by_contra hg1
    have hk0 : (Multiplicative.toAdd g : ℤ) ≠ 0 := by
      intro hz
      exact hg1 (Multiplicative.toAdd.injective (by simpa using hz))
    have hmem := (Subgroup.mem_iInf.mp hg) (Multiplicative.toAdd g).natAbs
    rw [Subgroup.mem_zpowers_iff] at hmem
    obtain ⟨t, ht⟩ := hmem
    have hadd := congrArg Multiplicative.toAdd ht
    simp only [toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at hadd
    have hdvd : ((2 ^ ((Multiplicative.toAdd g).natAbs + 2) : ℕ) : ℤ) ∣
        (Multiplicative.toAdd g : ℤ) :=
      ⟨t, by push_cast; linarith⟩
    have hnat : 2 ^ ((Multiplicative.toAdd g).natAbs + 2) ∣ (Multiplicative.toAdd g).natAbs :=
      Int.natCast_dvd.mp hdvd
    have hpos : 0 < (Multiplicative.toAdd g).natAbs := Int.natAbs_pos.mpr hk0
    have hle : 2 ^ ((Multiplicative.toAdd g).natAbs + 2) ≤ (Multiplicative.toAdd g).natAbs :=
      Nat.le_of_dvd hpos hnat
    have hlt : (Multiplicative.toAdd g).natAbs <
        2 ^ ((Multiplicative.toAdd g).natAbs + 2) := by
      have h1 : (Multiplicative.toAdd g).natAbs < 2 ^ (Multiplicative.toAdd g).natAbs :=
        Nat.lt_two_pow_self
      have h2 : 2 ^ (Multiplicative.toAdd g).natAbs ≤
          2 ^ ((Multiplicative.toAdd g).natAbs + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega

/-- Explicit nontrivial 3-cycle $(x\ y\ z)$ in `AltLetter6`. -/
def cycleXYZ : AltLetter6 :=
  ⟨Equiv.swap .x .y * Equiv.swap .y .z,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      ⟨.x, .y, by decide, rfl⟩ ⟨.y, .z, by decide, rfl⟩⟩

theorem cycleXYZ_ne_one : cycleXYZ ≠ 1 := by
  intro h
  have hy := congrArg (fun σ : AltLetter6 ↦ (σ : Equiv.Perm Letter6) .y) h
  revert hy
  decide

/-- **Universal witness for proof-step discrepancy in
`\label{lem:effectiveness-via-stabilizer-quotients}`:** for every `G`, `N : ResidualChain G`,
`ℓ : ℕ`, and `g : G`, the element `tildeAut N ℓ (g, cycleXYZ)` always lies in
`levelStabilizer (Gamma N ℓ) 1` while `psiAction N ℓ cycleXYZ ≠ 1`. At `ℓ = 1`, this exhibits
`tildeAut N 1 (g, cycleXYZ)` in $\mathrm{St}_{\Gamma_1}(1)$ with nontrivial $\psi_2(\sigma)$,
refuting the deduction in `arxiv_v2.tex` lines 1017--1022 at $k = \ell + 1 = 2$. -/
theorem tildeAut_mem_levelStabilizer_one_and_psiAction_ne_one {G : Type*} [Group G]
    (N : ResidualChain G) (ℓ : ℕ) (g : G) :
    tildeAut N ℓ (g, cycleXYZ) ∈ SeqTreeAut.levelStabilizer (Gamma N ℓ) 1 ∧
      psiAction N ℓ cycleXYZ ≠ 1 := by
  refine ⟨SeqTreeAut.mem_levelStabilizer_one_iff.mpr
    ⟨tildeAut_mem_Gamma N ℓ (g, cycleXYZ), firstLevelPerm_tildeAut N ℓ (g, cycleXYZ)⟩, ?_⟩
  intro h
  exact cycleXYZ_ne_one ((injective_iff_map_eq_one (psiAction N ℓ)).mp
    (psiAction_injective N ℓ) cycleXYZ h)

/-- **Concrete witness on `dyadicChain : ResidualChain (Multiplicative ℤ)`:** at $\ell = 1$
(`1` in 0-based indexing corresponds to $\ell = 1$ shift and $k = 2$ level actions), the generator
pair `h = (Multiplicative.ofAdd 1, cycleXYZ)` satisfies
$\widetilde{h}^{[1]} \in \mathrm{St}_{\Gamma_1}(1)$ yet both $\varphi_2(g) \neq \mathrm{id}$
and $\psi_2(\sigma) \neq \mathrm{id}$. -/
theorem tildeAut_mem_levelStabilizer_one_and_actions_ne_one :
    let g : Multiplicative ℤ := Multiplicative.ofAdd 1
    tildeAut dyadicChain 1 (g, cycleXYZ) ∈ SeqTreeAut.levelStabilizer (Gamma dyadicChain 1) 1 ∧
      phiAction dyadicChain 1 g ≠ 1 ∧ psiAction dyadicChain 1 cycleXYZ ≠ 1 := by
  intro g
  refine ⟨(tildeAut_mem_levelStabilizer_one_and_psiAction_ne_one dyadicChain 1 g).1, ?_,
    (tildeAut_mem_levelStabilizer_one_and_psiAction_ne_one dyadicChain 1 g).2⟩
  rw [ne_eq, phiAction_eq_one_iff]
  intro hmem
  change Multiplicative.ofAdd (1 : ℤ) ∈
    Subgroup.zpowers (Multiplicative.ofAdd ((2 : ℤ) ^ 3)) at hmem
  rw [Subgroup.mem_zpowers_iff] at hmem
  obtain ⟨t, ht⟩ := hmem
  have hadd := congrArg Multiplicative.toAdd ht
  simp only [toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at hadd
  omega

/-- Concrete non-vacuity check on `dyadicChain : ResidualChain (Multiplicative ℤ)`:
`Gamma dyadicChain 0` is a finitely generated, infinite, non-commutative branch group receiving a
Frattini embedding from `Multiplicative ℤ`. -/
theorem dyadicChain_branch_and_fratini_witness :
    Group.FG (Gamma dyadicChain 0) ∧ Group.IsBranchGroup (Gamma dyadicChain 0) ∧
      Infinite (Gamma dyadicChain 0) ∧ ¬ IsMulCommutative (Gamma dyadicChain 0) ∧
      Group.IsFrattiniEmbedding (gammaEmbed dyadicChain 0) :=
  have hBr : Group.IsBranchGroup (Gamma dyadicChain 0) := isBranchGroup_Gamma dyadicChain 0
  ⟨fg_Gamma dyadicChain 0, hBr, hBr.infinite,
    fun (_ : IsMulCommutative (Gamma dyadicChain 0)) ↦
      Group.not_isBranchGroup_of_isMulCommutative hBr,
    fratiniEmbedding_tildeAut dyadicChain 0⟩

/-- Concrete non-vacuity check of `main_embedding_theorem` on `Multiplicative ℤ`: yields an
infinite non-commutative finitely generated, recursively presented, $\mathrm{EFRF}^+$ branch group
with solvable word problem receiving a Frattini embedding from `Multiplicative ℤ`. -/
theorem multiplicative_int_main_embedding_witness :
    ∃ (Γ : Type) (_ : Group Γ) (ι : Multiplicative ℤ →* Γ),
      Group.FG Γ ∧ Group.IsBranchGroup Γ ∧ Infinite Γ ∧ ¬ IsMulCommutative Γ ∧
        Group.IsFrattiniEmbedding ι ∧ Group.IsRecursivelyPresented Γ ∧
        Group.IsEFRFPlus Γ ∧ Group.HasSolvableWordProblem Γ := by
  have hE : Group.IsEFRFPlus (Multiplicative ℤ) := Group.isEFRFPlus_multiplicative_int
  have hWP : Group.HasSolvableWordProblem (Multiplicative ℤ) :=
    Group.hasSolvableWordProblem_multiplicative_int
  have hR : Group.IsRecursivelyPresented (Multiplicative ℤ) := hWP.isRecursivelyPresented
  have hFG : Group.FG (Multiplicative ℤ) := hWP.fg
  have hRF : Group.ResiduallyFinite (Multiplicative ℤ) := hE.residuallyFinite
  obtain ⟨Γ, _, ι, hFGΓ, hBrΓ, hFrat, hpres⟩ := main_embedding_theorem (Multiplicative ℤ)
  obtain ⟨hRΓ, hEΓ⟩ := hpres hR hE
  refine ⟨Γ, inferInstance, ι, hFGΓ, hBrΓ, hBrΓ.infinite,
    fun (_ : IsMulCommutative Γ) ↦ Group.not_isBranchGroup_of_isMulCommutative hBrΓ,
    hFrat, hRΓ, hEΓ, hEΓ.hasSolvableWordProblem_of_isRecursivelyPresented hRΓ⟩

/-- Concrete non-vacuity check on `Group.MillerGroup 0 0 Fin.elim0`: verifies joint
satisfiability of all `main_embedding_theorem` hypotheses (including recursive presentability and
$\mathrm{EFRF}^+$) on a finitely presented `MillerGroup`. -/
theorem millerGroup_empty_main_embedding_witness :
    ∃ (Γ : Type) (_ : Group Γ) (ι : Group.MillerGroup 0 0 Fin.elim0 →* Γ),
      Group.FG Γ ∧ Group.IsBranchGroup Γ ∧ Group.IsFrattiniEmbedding ι ∧
        Group.IsRecursivelyPresented Γ ∧ Group.IsEFRFPlus Γ := by
  have hE : Group.IsEFRFPlus (Group.MillerGroup 0 0 Fin.elim0) :=
    Group.isEFRFPlus_millerGroup 0 0 Fin.elim0
  have hR : Group.IsRecursivelyPresented (Group.MillerGroup 0 0 Fin.elim0) :=
    Group.isRecursivelyPresented_millerGroup 0 0 Fin.elim0
  have hFG : Group.FG (Group.MillerGroup 0 0 Fin.elim0) := hE.fg
  have hRF : Group.ResiduallyFinite (Group.MillerGroup 0 0 Fin.elim0) := inferInstance
  obtain ⟨Γ, _, ι, hFGΓ, hBrΓ, hFrat, hpres⟩ :=
    main_embedding_theorem (Group.MillerGroup 0 0 Fin.elim0)
  obtain ⟨hRΓ, hEΓ⟩ := hpres hR hE
  exact ⟨Γ, inferInstance, ι, hFGΓ, hBrΓ, hFrat, hRΓ, hEΓ⟩

end

end Papers.arxiv_2509_12161
