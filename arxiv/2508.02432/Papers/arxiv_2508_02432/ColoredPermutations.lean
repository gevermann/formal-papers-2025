module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Liu, "Descent sets of cyclic
   permutations in types B and D", arXiv:2508.02432, https://arxiv.org/abs/2508.02432. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_02432.InverseBijection
public import «Papers».arxiv_2508_02432.ColoredEulerianCLT
public import «Papers».arxiv_2508_02432.CyclicMoments
public import «Papers».arxiv_2508_02432.BackgroundStats

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic Colored Permutations, Colored Bijection, and Asymptotic Normality (Appendix B)

This module formalizes Appendix B (`\label{appendix:B}`, `main.tex:1208-1275`) of Kevin Liu,
*Descent sets of cyclic permutations in types B and D* (`arXiv:2508.02432`), under standard Lean
axioms:

1. **Unsigned restriction of $\phi, \psi$**: `unsignedPhi` and `unsignedPsi` on `Equiv.Perm`,
   forming mutual inverses between `cyclicPerms (n + 1)` and `Equiv.Perm (Fin n)` that preserve
   descents on $\{1, \dots, n - 1\}$.
2. **Cyclic colored permutations**: `IsCyclicColoredPerm`, `cyclicColoredPerms`,
   `cyclicColoredPermsWithColor`, and `cyclicColoredPermsWithColors` on the canonical carrier
   `ColoredPerm r n = TauCeti.WreathProduct (Multiplicative (ZMod r)) (Fin n)`, together with the
   product-transfer identity to `cyclicPerms n ×ˢ colorVecsIn r n C`.
3. **Colored bijection (`\label{thm:Snr}`)**: `phiColored`, `psiColored`, and `phiColoredEquiv`,
   proving the repaired Theorem B.1 (`thm_Snr_repaired`) together with a general impossibility
   counterexample (`thm_Snr_literal_counterexample`) and concrete witness
   (`thm_Snr_literal_counterexample_witness`) for the literal claim in `main.tex:1237`.
4. **Descent and flag major index bounds (Remark B.2)**: `remark_colored_des_diff`, bounding
   the symmetric difference of descent sets by $\{n, n + 1\}$, `|des(w) - des(Φ(w))| ≤ 2`, and
   `fmaj(Φ(w)) ≤ fmaj(w) ≤ fmaj(Φ(w)) + r n + r`.
5. **Asymptotic normality (`\label{thm:coloredCLT}`)**: exact mean and variance agreement for
   $n \ge 5$, $|C|$-to-1 pushforward of the uniform measure under `phiColored`, and standardized
   central limit theorems for `coloredDesStat` and `coloredFmajStat` on
   `cyclicColoredPermsWithColors r (n + 1) C` (`thm_coloredCLT`).

## Source correspondence

- `main.tex` (`arXiv:2508.02432`): Appendix B
  (`\label{appendix:B}`), lines 1208–1275 (`\label{thm:Snr}`, Remark B.2, `\label{thm:coloredCLT}`).
  See `README.md#formalization-notes` for formalization notes on Theorem B.1.
-/

public section

namespace Papers.arxiv_2508_02432

open Equiv Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Unsigned Elizalde Bijection Induced by `phi` and `psi` -/

section UnsignedBijection

/-- Unsigned bijection $\phi : \mathfrak{C}_{S, n + 1} \to S_n$ obtained by restricting `phi n`
to positively embedded permutations `SignedPerm.permEmbedHom (n + 1)`. -/
def unsignedPhi (n : ℕ) (ω : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  (phi n (SignedPerm.permEmbedHom (n + 1) ω)).perm

lemma unsignedPhi_def (n : ℕ) (ω : Equiv.Perm (Fin (n + 1))) :
    unsignedPhi n ω = (phi n (SignedPerm.permEmbedHom (n + 1) ω)).perm := by rfl

/-- Unsigned inverse $\psi : S_n \to \mathfrak{C}_{S, n + 1}$ obtained by restricting `psi n`
to positively embedded permutations `SignedPerm.permEmbedHom n`. -/
def unsignedPsi (n : ℕ) (ω' : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (psi n (SignedPerm.permEmbedHom n ω')).perm

lemma unsignedPsi_def (n : ℕ) (ω' : Equiv.Perm (Fin n)) :
    unsignedPsi n ω' = (psi n (SignedPerm.permEmbedHom n ω')).perm := by rfl

private lemma negStat_permEmbedHom {m : ℕ} (ω : Equiv.Perm (Fin m)) :
    negStat (SignedPerm.permEmbedHom m ω) = 0 := by
  rw [negStat_eq_negCount, SignedPerm.negCount_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro k _; simp [SignedPerm.isNegative_iff, SignedPerm.permEmbedHom_sign]

private lemma eq_permEmbedHom_of_negStat_zero {m : ℕ} {σ : SignedPerm m}
    (h0 : negStat σ = 0) : σ = SignedPerm.permEmbedHom m σ.perm := by
  rw [negStat_eq_negCount, SignedPerm.negCount_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff] at h0
  rw [SignedPerm.permEmbedHom_def]
  cases σ with
  | mk perm sign =>
    congr 1; funext k
    have hnk := h0 (Finset.mem_univ k)
    simp only [SignedPerm.isNegative_iff] at hnk
    exact Bool.eq_false_iff.mpr hnk

private lemma permEmbedHom_mem_cyclicSignedPermsPos {n : ℕ} {ω : Equiv.Perm (Fin (n + 1))}
    (hω : IsCyclicPerm ω) : SignedPerm.permEmbedHom (n + 1) ω ∈ cyclicSignedPermsPos n := by
  rw [mem_cyclicSignedPermsPos_iff, isCyclicSignedPerm_iff, SignedPerm.permEmbedHom_perm,
    SignedPerm.isNegative_iff, SignedPerm.permEmbedHom_sign]
  exact ⟨hω, by simp⟩

private lemma phi_permEmbedHom_eq {n : ℕ} {ω : Equiv.Perm (Fin (n + 1))} (hω : IsCyclicPerm ω) :
    phi n (SignedPerm.permEmbedHom (n + 1) ω) = SignedPerm.permEmbedHom n (unsignedPhi n ω) :=
  eq_permEmbedHom_of_negStat_zero <| by
    rw [negStat_phi_eq (permEmbedHom_mem_cyclicSignedPermsPos hω), negStat_permEmbedHom]

private lemma psi_permEmbedHom_eq (n : ℕ) (ω' : Equiv.Perm (Fin n)) :
    psi n (SignedPerm.permEmbedHom n ω') = SignedPerm.permEmbedHom (n + 1) (unsignedPsi n ω') :=
  eq_permEmbedHom_of_negStat_zero <| by rw [negStat_psi_eq, negStat_permEmbedHom]

/-- `unsignedPsi n` always produces a cyclic permutation in $S_{n + 1}$. -/
theorem isCyclicPerm_unsignedPsi (n : ℕ) (ω' : Equiv.Perm (Fin n)) :
    IsCyclicPerm (unsignedPsi n ω') := by
  have hpos := psi_mem_cyclicSignedPermsPos n (SignedPerm.permEmbedHom n ω')
  rw [unsignedPsi_def]
  exact (isCyclicSignedPerm_iff _).mp ((mem_cyclicSignedPermsPos_iff _).mp hpos).1

/-- Left inverse `unsignedPsi n (unsignedPhi n ω) = ω` for cyclic $\omega \in S_{n + 1}$. -/
theorem unsignedPsi_unsignedPhi {n : ℕ} {ω : Equiv.Perm (Fin (n + 1))} (hω : IsCyclicPerm ω) :
    unsignedPsi n (unsignedPhi n ω) = ω := by
  rw [unsignedPsi_def, ← phi_permEmbedHom_eq hω,
    psi_phi_eq (permEmbedHom_mem_cyclicSignedPermsPos hω), SignedPerm.permEmbedHom_perm]

/-- Right inverse `unsignedPhi n (unsignedPsi n ω') = ω'` for all $\omega' \in S_n$. -/
theorem unsignedPhi_unsignedPsi (n : ℕ) (ω' : Equiv.Perm (Fin n)) :
    unsignedPhi n (unsignedPsi n ω') = ω' := by
  rw [unsignedPhi_def, ← psi_permEmbedHom_eq, phi_psi_eq, SignedPerm.permEmbedHom_perm]

/-- `unsignedPhi n` preserves unsigned descents at every position $i \in \{1, \dots, n - 1\}$. -/
theorem unsignedPhi_descent_iff {n : ℕ} {ω : Equiv.Perm (Fin (n + 1))} (hω : IsCyclicPerm ω)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    ω ⟨i, by omega⟩ < ω ⟨i - 1, by omega⟩ ↔
      unsignedPhi n ω ⟨i, hin⟩ < unsignedPhi n ω ⟨i - 1, by omega⟩ := by
  have hdes := descentSet_phi_inter_Icc (permEmbedHom_mem_cyclicSignedPermsPos hω)
  rw [phi_permEmbedHom_eq hω] at hdes
  have hi_icc : i ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hi1, by omega⟩
  have hmem : i ∈ descentSet (SignedPerm.permEmbedHom (n + 1) ω) ↔
      i ∈ descentSet (SignedPerm.permEmbedHom n (unsignedPhi n ω)) := by
    simpa [hi_icc] using Finset.ext_iff.mp hdes i
  rw [mem_descentSet_permEmbedHom_iff, mem_descentSet_permEmbedHom_iff] at hmem
  simp only [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff] at hmem
  have h1 : (⟨(⟨i - 1, by omega⟩ : Fin (n + 1)).val + 1, by dsimp; omega⟩ : Fin (n + 1)) =
      ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
  have h2 : (⟨(⟨i - 1, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
      ⟨i, hin⟩ := Fin.ext (by dsimp; omega)
  constructor
  · intro hlt
    obtain ⟨_, _, hlt'⟩ := hmem.mp ⟨⟨hi1, by omega⟩, by omega, by rwa [h1]⟩
    simpa [h2] using hlt'
  · intro hlt
    obtain ⟨_, _, hlt'⟩ := hmem.mpr ⟨⟨hi1, hin⟩, by omega, by rwa [h2]⟩
    simpa [h1] using hlt'

end UnsignedBijection

/-! ### Cyclic Colored Permutations on `ColoredPerm r n` -/

section CyclicColoredPermutations

/-- A colored permutation $w = (\omega, \tau) \in S_{n, r}$ is *cyclic* if its underlying
permutation $\omega \in S_n$ consists of a single cycle of length $n$ (`main.tex:1225`). -/
def IsCyclicColoredPerm {r n : ℕ} (w : ColoredPerm r n) : Prop :=
  IsCyclicPerm w.right

lemma isCyclicColoredPerm_def {r n : ℕ} (w : ColoredPerm r n) :
    IsCyclicColoredPerm w = IsCyclicPerm w.right := by rfl

@[simp, grind =] lemma isCyclicColoredPerm_iff {r n : ℕ} (w : ColoredPerm r n) :
    IsCyclicColoredPerm w ↔ IsCyclicPerm w.right := Iff.rfl

instance instDecidablePredIsCyclicColoredPerm (r n : ℕ) :
    DecidablePred (IsCyclicColoredPerm (r := r) (n := n)) :=
  fun w ↦ inferInstanceAs (Decidable (IsCyclicPerm w.right))

/-- The finset $\mathfrak{C}_{S, n, r}$ of cyclic colored permutations in $S_{n, r}$
(`main.tex:1225`). -/
def cyclicColoredPerms (r n : ℕ) [NeZero r] : Finset (ColoredPerm r n) :=
  Finset.univ.filter IsCyclicColoredPerm

lemma cyclicColoredPerms_def (r n : ℕ) [NeZero r] :
    cyclicColoredPerms r n = Finset.univ.filter IsCyclicColoredPerm := by rfl

@[simp, grind =] lemma mem_cyclicColoredPerms_iff {r n : ℕ} [NeZero r] (w : ColoredPerm r n) :
    w ∈ cyclicColoredPerms r n ↔ IsCyclicColoredPerm w := by
  simp [cyclicColoredPerms_def]

/-- The finset of cyclic colored permutations in $S_{n, r}$ with fixed total color
$c \in \mathbb{Z}_r$ (`main.tex:1225, 1238`). -/
def cyclicColoredPermsWithColor (r n : ℕ) [NeZero r] (c : ZMod r) : Finset (ColoredPerm r n) :=
  (cyclicColoredPerms r n).filter fun w ↦ coloredTotalColor w = c

lemma cyclicColoredPermsWithColor_def (r n : ℕ) [NeZero r] (c : ZMod r) :
    cyclicColoredPermsWithColor r n c =
      (cyclicColoredPerms r n).filter fun w ↦ coloredTotalColor w = c := by rfl

@[simp, grind =] lemma mem_cyclicColoredPermsWithColor_iff {r n : ℕ} [NeZero r] (c : ZMod r)
    (w : ColoredPerm r n) :
    w ∈ cyclicColoredPermsWithColor r n c ↔ IsCyclicColoredPerm w ∧ coloredTotalColor w = c := by
  simp [cyclicColoredPermsWithColor_def]

/-- The finset of cyclic colored permutations in $S_{n, r}$ with total color in a subset
$C \subseteq \mathbb{Z}_r$ (`main.tex:1273`). -/
def cyclicColoredPermsWithColors (r n : ℕ) [NeZero r] (C : Finset (ZMod r)) :
    Finset (ColoredPerm r n) :=
  (cyclicColoredPerms r n).filter fun w ↦ coloredTotalColor w ∈ C

lemma cyclicColoredPermsWithColors_def (r n : ℕ) [NeZero r] (C : Finset (ZMod r)) :
    cyclicColoredPermsWithColors r n C =
      (cyclicColoredPerms r n).filter fun w ↦ coloredTotalColor w ∈ C := by rfl

@[simp, grind =] lemma mem_cyclicColoredPermsWithColors_iff {r n : ℕ} [NeZero r]
    (C : Finset (ZMod r)) (w : ColoredPerm r n) :
    w ∈ cyclicColoredPermsWithColors r n C ↔
      IsCyclicColoredPerm w ∧ coloredTotalColor w ∈ C := by
  simp [cyclicColoredPermsWithColors_def]

/-- Under `(coloredPermEquiv r n).symm`, `cyclicColoredPermsWithColors r n C` is the exact image
of `cyclicPerms n ×ˢ colorVecsIn r n C`. -/
theorem cyclicColoredPermsWithColors_eq_map_product (r n : ℕ) [NeZero r] (C : Finset (ZMod r)) :
    cyclicColoredPermsWithColors r n C =
      (cyclicPerms n ×ˢ colorVecsIn r n C).map (coloredPermEquiv r n).symm.toEmbedding := by
  ext w
  simp only [mem_cyclicColoredPermsWithColors_iff, isCyclicColoredPerm_iff,
    coloredTotalColor_def, Finset.mem_map, Finset.mem_product, mem_cyclicPerms_iff,
    mem_colorVecsIn_iff, Equiv.coe_toEmbedding]
  constructor
  · intro h
    exact ⟨coloredPermEquiv r n w, by simpa only [coloredPermEquiv_apply] using h,
      (coloredPermEquiv r n).symm_apply_apply w⟩
  · rintro ⟨p, hp, rfl⟩
    simpa [coloredPermColorVec_equiv_symm] using hp

/-- Cardinality of `cyclicColoredPermsWithColors r (n + 1) C`: $|C| \cdot r^n \cdot n!$. -/
@[simp] theorem card_cyclicColoredPermsWithColors_succ (r n : ℕ) [NeZero r]
    (C : Finset (ZMod r)) :
    (cyclicColoredPermsWithColors r (n + 1) C).card = C.card * r ^ n * n.factorial := by
  rw [cyclicColoredPermsWithColors_eq_map_product, Finset.card_map, Finset.card_product,
    card_cyclicPerms_succ, card_colorVecsIn (Nat.succ_pos n) C, Nat.succ_sub_one]
  ring

/-- For $n \ge 1$ and nonempty $C \subseteq \mathbb{Z}_r$, `cyclicColoredPermsWithColors r n C`
is nonempty. -/
theorem cyclicColoredPermsWithColors_nonempty {r n : ℕ} [NeZero r] (hn : 1 ≤ n)
    {C : Finset (ZMod r)} (hC : C.Nonempty) :
    (cyclicColoredPermsWithColors r n C).Nonempty := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [← Finset.card_pos, card_cyclicColoredPermsWithColors_succ]
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hCpos : 0 < C.card := hC.card_pos
  positivity

/-- Cardinality of `cyclicColoredPermsWithColor r (n + 1) c`: $r^n \cdot n!$. -/
@[simp] theorem card_cyclicColoredPermsWithColor_succ (r n : ℕ) [NeZero r] (c : ZMod r) :
    (cyclicColoredPermsWithColor r (n + 1) c).card = r ^ n * n.factorial := by
  have heq : cyclicColoredPermsWithColor r (n + 1) c =
      cyclicColoredPermsWithColors r (n + 1) {c} := by ext w; simp
  rw [heq, card_cyclicColoredPermsWithColors_succ, Finset.card_singleton, one_mul]

end CyclicColoredPermutations

/-! ### Colored Bijection $\Phi$ and Fixed-Color Inverse $\Psi_c$ -/

section ColoredBijection

/-- The colored map $\Phi : \mathfrak{C}_{S, n + 1, r} \to S_{n, r}$ sending $(\omega, \tau)$ to
$(\phi(\omega), \tau|_{[n]})$ (`main.tex:1243`). -/
def phiColored (r n : ℕ) (w : ColoredPerm r (n + 1)) : ColoredPerm r n :=
  (coloredPermEquiv r n).symm
    (unsignedPhi n w.right, fun i : Fin n ↦ coloredPermColorVec w i.castSucc)

lemma phiColored_def (r n : ℕ) (w : ColoredPerm r (n + 1)) :
    phiColored r n w =
      (coloredPermEquiv r n).symm
        (unsignedPhi n w.right, fun i : Fin n ↦ coloredPermColorVec w i.castSucc) := by rfl

@[simp, grind =] lemma phiColored_right (r n : ℕ) (w : ColoredPerm r (n + 1)) :
    (phiColored r n w).right = unsignedPhi n w.right := by
  simp [phiColored_def]

@[grind =] lemma phiColored_colorVec (r n : ℕ) (w : ColoredPerm r (n + 1)) (i : Fin n) :
    coloredPermColorVec (phiColored r n w) i = coloredPermColorVec w i.castSucc := by
  rw [phiColored_def, coloredPermColorVec_equiv_symm]

/-- The fixed-color inverse $\Psi_c : S_{n, r} \to \mathfrak{C}_{S, n + 1, r}$ sending
$(\omega', \tau')$ to $(\psi(\omega'), \tau)$ with
$\tau(n + 1) = c - \sum_{i \in [n]} \tau'(i)$ (`main.tex:1250-1255`). -/
def psiColored (r n : ℕ) (c : ZMod r) (w' : ColoredPerm r n) : ColoredPerm r (n + 1) :=
  (coloredPermEquiv r (n + 1)).symm
    (unsignedPsi n w'.right,
      Fin.snoc (coloredPermColorVec w') (c - ∑ i : Fin n, coloredPermColorVec w' i))

lemma psiColored_def (r n : ℕ) (c : ZMod r) (w' : ColoredPerm r n) :
    psiColored r n c w' =
      (coloredPermEquiv r (n + 1)).symm
        (unsignedPsi n w'.right,
          Fin.snoc (coloredPermColorVec w') (c - ∑ i : Fin n, coloredPermColorVec w' i)) := by
  rfl

@[simp, grind =] lemma psiColored_right (r n : ℕ) (c : ZMod r) (w' : ColoredPerm r n) :
    (psiColored r n c w').right = unsignedPsi n w'.right := by
  simp [psiColored_def]

@[grind =] lemma psiColored_colorVec_castSucc (r n : ℕ) (c : ZMod r) (w' : ColoredPerm r n)
    (i : Fin n) :
    coloredPermColorVec (psiColored r n c w') i.castSucc = coloredPermColorVec w' i := by
  rw [psiColored_def, coloredPermColorVec_equiv_symm]; dsimp only; exact Fin.snoc_castSucc ..

@[grind =] lemma psiColored_colorVec_last (r n : ℕ) (c : ZMod r) (w' : ColoredPerm r n) :
    coloredPermColorVec (psiColored r n c w') (Fin.last n) =
      c - ∑ i : Fin n, coloredPermColorVec w' i := by
  rw [psiColored_def, coloredPermColorVec_equiv_symm]; dsimp only; exact Fin.snoc_last ..

/-- `psiColored r n c w'` has total color `c`. -/
@[simp] theorem coloredTotalColor_psiColored (r n : ℕ) (c : ZMod r) (w' : ColoredPerm r n) :
    coloredTotalColor (psiColored r n c w') = c := by
  rw [coloredTotalColor_def, Fin.sum_univ_castSucc]
  simp only [psiColored_colorVec_castSucc, psiColored_colorVec_last, add_sub_cancel]

/-- `psiColored r n c` lands in `cyclicColoredPermsWithColor r (n + 1) c`. -/
theorem psiColored_mem_cyclicColoredPermsWithColor {r n : ℕ} [NeZero r] (c : ZMod r)
    (w' : ColoredPerm r n) :
    psiColored r n c w' ∈ cyclicColoredPermsWithColor r (n + 1) c := by
  rw [mem_cyclicColoredPermsWithColor_iff, isCyclicColoredPerm_iff, psiColored_right]
  exact ⟨isCyclicPerm_unsignedPsi n w'.right, coloredTotalColor_psiColored r n c w'⟩

/-- Right inverse identity $\Phi(\Psi_c(w')) = w'$. -/
@[simp] theorem phiColored_psiColored (r n : ℕ) (c : ZMod r) (w' : ColoredPerm r n) :
    phiColored r n (psiColored r n c w') = w' := by
  apply (coloredPermEquiv r n).injective
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · simp only [coloredPermEquiv_apply, phiColored_right, psiColored_right, unsignedPhi_unsignedPsi]
  · simp only [coloredPermEquiv_apply, phiColored_colorVec, psiColored_colorVec_castSucc]

/-- Left inverse $\Psi_c(\Phi(w)) = w$ for cyclic $w \in S_{n + 1, r}$ of total color `c`. -/
theorem psiColored_phiColored {r n : ℕ} {c : ZMod r} {w : ColoredPerm r (n + 1)}
    (hcyc : IsCyclicColoredPerm w) (hcol : coloredTotalColor w = c) :
    psiColored r n c (phiColored r n w) = w := by
  apply (coloredPermEquiv r (n + 1)).injective
  refine Prod.ext ?_ (funext fun j ↦ ?_)
  · simp only [coloredPermEquiv_apply, psiColored_right, phiColored_right,
      unsignedPsi_unsignedPhi hcyc]
  · refine Fin.lastCases ?_ ?_ j
    · simp only [coloredPermEquiv_apply, psiColored_colorVec_last, phiColored_colorVec]
      rw [coloredTotalColor_def, Fin.sum_univ_castSucc] at hcol
      exact (eq_sub_of_add_eq' hcol).symm
    · intro i
      simp only [coloredPermEquiv_apply, psiColored_colorVec_castSucc, phiColored_colorVec]

/-- Explicit fixed-color bijection
$\Phi|_{\{w \in \mathfrak{C}_{S, n + 1, r} : \mathrm{color}(w) = c\}} \simeq S_{n, r}$
(`main.tex:1238, 1250-1255`). -/
def phiColoredEquiv (r n : ℕ) [NeZero r] (c : ZMod r) :
    {w : ColoredPerm r (n + 1) // w ∈ cyclicColoredPermsWithColor r (n + 1) c} ≃
      ColoredPerm r n where
  toFun w := phiColored r n w.1
  invFun w' := ⟨psiColored r n c w', psiColored_mem_cyclicColoredPermsWithColor c w'⟩
  left_inv w := Subtype.ext <| by
    have hm := (mem_cyclicColoredPermsWithColor_iff c w.1).mp w.2
    exact psiColored_phiColored hm.1 hm.2
  right_inv w' := phiColored_psiColored r n c w'

@[simp] lemma phiColoredEquiv_apply {r n : ℕ} [NeZero r] (c : ZMod r)
    (w : {w : ColoredPerm r (n + 1) // w ∈ cyclicColoredPermsWithColor r (n + 1) c}) :
    phiColoredEquiv r n c w = phiColored r n w.1 := by rfl

@[simp] lemma phiColoredEquiv_symm_apply {r n : ℕ} [NeZero r] (c : ZMod r)
    (w' : ColoredPerm r n) :
    ((phiColoredEquiv r n c).symm w').1 = psiColored r n c w' := by rfl

end ColoredBijection

/-! ### Theorem B.1 (`\label{thm:Snr}`): Repaired Statement, Counterexample, and Remark B.2 -/

section TheoremSnrAndRemark

/-- Core descent-set preservation of `phiColored` on $\{1, \dots, n - 1\}$
(`main.tex:1243-1248`). -/
theorem coloredDesSet_phiColored_inter_Icc {r n : ℕ} {w : ColoredPerm r (n + 1)}
    (hcyc : IsCyclicColoredPerm w) :
    coloredDesSet w ∩ Finset.Icc 1 (n - 1) =
      coloredDesSet (phiColored r n w) ∩ Finset.Icc 1 (n - 1) := by
  ext i; simp only [Finset.mem_inter, Finset.mem_Icc]
  refine and_congr_left fun hi ↦ ?_
  have hi1 : 1 ≤ i := hi.1
  have hin : i < n := by omega
  have hin1 : i < n + 1 := by omega
  rw [mem_coloredDesSet_iff_eval, mem_coloredDesSet_iff_eval]
  have hne1 : i ≠ n + 1 := by omega
  have hne2 : i ≠ n := by omega
  simp only [hne1, hne2, false_and, or_false]
  have hc_i : coloredPermColorVec (phiColored r n w) ⟨i, hin⟩ =
      coloredPermColorVec w ⟨i, hin1⟩ := phiColored_colorVec r n w ⟨i, hin⟩
  have hc_im1 : coloredPermColorVec (phiColored r n w) ⟨i - 1, by omega⟩ =
      coloredPermColorVec w ⟨i - 1, by omega⟩ := phiColored_colorVec r n w ⟨i - 1, by omega⟩
  have hdesc := unsignedPhi_descent_iff hcyc hi1 hin
  constructor
  · rintro ⟨_, h⟩
    refine ⟨⟨hi1, hin⟩, ?_⟩
    rw [hc_i, hc_im1, phiColored_right, ← hdesc]; exact h
  · rintro ⟨_, h⟩
    refine ⟨⟨hi1, hin1⟩, ?_⟩
    rw [hc_i, hc_im1, phiColored_right, ← hdesc] at h; exact h

/-- **Theorem B.1 (`\label{thm:Snr}`, repaired)**: for all $n \in \mathbb{N}$ (in particular
$n \ge 1$) and $r \ge 1$, `phiColored r n` preserves descents in $\{1, \dots, n - 1\}$ on
$\mathfrak{C}_{S, n + 1, r}$ and restricts to a bijection onto $S_{n, r}$ on every fixed-color
fiber (`main.tex:1234-1256`). -/
theorem thm_Snr_repaired (r n : ℕ) [NeZero r] :
    (∀ w ∈ cyclicColoredPerms r (n + 1),
      coloredDesSet w ∩ Finset.Icc 1 (n - 1) =
        coloredDesSet (phiColored r n w) ∩ Finset.Icc 1 (n - 1)) ∧
    ∀ c : ZMod r, Set.BijOn (phiColored r n)
      (cyclicColoredPermsWithColor r (n + 1) c : Set (ColoredPerm r (n + 1))) Set.univ := by
  refine ⟨fun w hw ↦ coloredDesSet_phiColored_inter_Icc ((mem_cyclicColoredPerms_iff w).mp hw),
    fun c ↦ ⟨fun _ _ ↦ trivial, fun a ha b hb hab ↦ ?_, fun w' _ ↦
      ⟨psiColored r n c w', psiColored_mem_cyclicColoredPermsWithColor c w',
        phiColored_psiColored r n c w'⟩⟩⟩
  have ha' := (mem_cyclicColoredPermsWithColor_iff c a).mp ha
  have hb' := (mem_cyclicColoredPermsWithColor_iff c b).mp hb
  have h := congrArg (psiColored r n c) hab
  rwa [psiColored_phiColored ha'.1 ha'.2, psiColored_phiColored hb'.1 hb'.2] at h

/-- **Counterexample to literal `\label{thm:Snr}(a)` (`main.tex:1237`)**: for every $r \ge 2$ and
$n \ge 1$, no map $\Phi : S_{n + 1, r} \to S_{n, r}$ whose fixed-color restrictions are bijections
can satisfy $\mathrm{Des}(w) \cap \{1, \dots, n - 1\} = \mathrm{Des}(\Phi(w))$ for all
$w \in \mathfrak{C}_{S, n + 1, r}$, because any $w' \in S_{n, r}$ with $\tau'(n) > 0$ has
$n \in \mathrm{Des}(w')$. -/
theorem thm_Snr_literal_counterexample {r n : ℕ} [NeZero r] (hr : 2 ≤ r) (hn : 1 ≤ n) :
    ∀ Φ : ColoredPerm r (n + 1) → ColoredPerm r n,
      (∀ c : ZMod r, Set.BijOn Φ
        (cyclicColoredPermsWithColor r (n + 1) c : Set (ColoredPerm r (n + 1))) Set.univ) →
      ¬ (∀ w ∈ cyclicColoredPerms r (n + 1),
        coloredDesSet w ∩ Finset.Icc 1 (n - 1) = coloredDesSet (Φ w)) := by
  intro Φ hbij hdes
  let w' : ColoredPerm r n := (coloredPermEquiv r n).symm (1, fun _ ↦ (1 : ZMod r))
  have h1val : (1 : ZMod r).val = 1 := by
    have : Fact (1 < r) := ⟨hr⟩
    exact ZMod.val_one r
  have hn_mem : n ∈ coloredDesSet w' := by
    rw [mem_coloredDesSet_iff_eval]; right
    refine ⟨rfl, hn, ?_⟩
    simp [w', h1val]
  obtain ⟨w, hw_col, hw_eq⟩ := (hbij 0).2.2 (Set.mem_univ w')
  have hw_cyc : w ∈ cyclicColoredPerms r (n + 1) :=
    (mem_cyclicColoredPerms_iff w).mpr ((mem_cyclicColoredPermsWithColor_iff 0 w).mp hw_col).1
  have heq := hdes w hw_cyc
  rw [hw_eq] at heq
  have hn_inter : n ∈ coloredDesSet w ∩ Finset.Icc 1 (n - 1) := heq.symm ▸ hn_mem
  have hn_le : n ≤ n - 1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hn_inter).2).2
  omega

/-- Concrete witness at $r = 2, n = 2$ showing `coloredDesSet w ∩ Finset.Icc 1 1 ≠
coloredDesSet (phiColored 2 2 w)` for $w \in \mathfrak{C}_{S, 3, 2}$. -/
theorem thm_Snr_literal_counterexample_witness :
    let w' : ColoredPerm 2 2 := (coloredPermEquiv 2 2).symm (1, fun _ ↦ (1 : ZMod 2))
    let w : ColoredPerm 2 3 := psiColored 2 2 0 w'
    w ∈ cyclicColoredPerms 2 3 ∧
      2 ∈ coloredDesSet (phiColored 2 2 w) ∧
      2 ∉ coloredDesSet w ∩ Finset.Icc 1 1 ∧
      coloredDesSet w ∩ Finset.Icc 1 1 ≠ coloredDesSet (phiColored 2 2 w) := by
  intro w' w
  have hw_col := psiColored_mem_cyclicColoredPermsWithColor (r := 2) (n := 2) 0 w'
  have hw_cyc : w ∈ cyclicColoredPerms 2 3 :=
    (mem_cyclicColoredPerms_iff w).mpr ((mem_cyclicColoredPermsWithColor_iff 0 w).mp hw_col).1
  have h2_mem : 2 ∈ coloredDesSet (phiColored 2 2 w) := by
    rw [phiColored_psiColored, mem_coloredDesSet_iff_eval]; right
    refine ⟨rfl, by omega, ?_⟩; simp [w']
  have h2_not : 2 ∉ coloredDesSet w ∩ Finset.Icc 1 1 := by simp
  exact ⟨hw_cyc, h2_mem, h2_not, fun h ↦ h2_not (h.symm ▸ h2_mem)⟩

/-- **Remark B.2 (`main.tex:1258-1260`)** and flag major index perturbation bounds under
`phiColored r n`: for every $w \in \mathfrak{C}_{S, n + 1, r}$,
1. $\mathrm{Des}(w) \triangle \mathrm{Des}(\Phi(w)) \subseteq \{n, n + 1\}$,
2. $|\mathrm{des}(w) - \mathrm{des}(\Phi(w))| \le 2$, and
3. $\mathrm{fmaj}(\Phi(w)) \le \mathrm{fmaj}(w) \le \mathrm{fmaj}(\Phi(w)) + r n + r$. -/
theorem remark_colored_des_diff {r n : ℕ} [NeZero r] {w : ColoredPerm r (n + 1)}
    (hw : w ∈ cyclicColoredPerms r (n + 1)) :
    symmDiff (coloredDesSet w) (coloredDesSet (phiColored r n w)) ⊆ {n, n + 1} ∧
      |(coloredDesStat w : ℝ) - (coloredDesStat (phiColored r n w) : ℝ)| ≤ 2 ∧
      coloredFmajStat (phiColored r n w) ≤ coloredFmajStat w ∧
      coloredFmajStat w ≤ coloredFmajStat (phiColored r n w) + (r * n + r) := by
  have hinter := coloredDesSet_phiColored_inter_Icc ((mem_cyclicColoredPerms_iff w).mp hw)
  set A := coloredDesSet w
  set B := coloredDesSet (phiColored r n w)
  have hA_sub : A ⊆ Finset.Icc 1 (n + 1) := coloredDesSet_subset_Icc w
  have hB_sub : B ⊆ Finset.Icc 1 n := coloredDesSet_subset_Icc (phiColored r n w)
  have hsd : symmDiff A B ⊆ {n, n + 1} := by
    intro i hi; rw [Finset.mem_symmDiff] at hi; simp only [Finset.mem_insert, Finset.mem_singleton]
    have hrange : 1 ≤ i ∧ i ≤ n + 1 := by
      rcases hi with ⟨hiA, _⟩ | ⟨hiB, _⟩
      · exact Finset.mem_Icc.mp (hA_sub hiA)
      · have h := Finset.mem_Icc.mp (hB_sub hiB); omega
    by_contra hne; push Not at hne
    have hi_icc : i ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hrange.1, by omega⟩
    have hiff : i ∈ A ↔ i ∈ B := by simpa [A, B, hi_icc] using Finset.ext_iff.mp hinter i
    rcases hi with ⟨hiA, hiB⟩ | ⟨hiB, hiA⟩
    · exact hiB (hiff.mp hiA)
    · exact hiA (hiff.mpr hiB)
  have hcard_le2 : ({n, n + 1} : Finset ℕ).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hAB : (A \ B).card ≤ 2 :=
    (Finset.card_le_card fun x hx ↦ hsd (Finset.mem_symmDiff.mpr
      (Or.inl (Finset.mem_sdiff.mp hx)))).trans hcard_le2
  have hBA : (B \ A).card ≤ 2 :=
    (Finset.card_le_card fun x hx ↦ hsd (Finset.mem_symmDiff.mpr
      (Or.inr (Finset.mem_sdiff.mp hx)))).trans hcard_le2
  have hA_le : A.card ≤ B.card + 2 := by
    have := Finset.card_sdiff_add_card_inter A B
    have : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right; omega
  have hB_le : B.card ≤ A.card + 2 := by
    have := Finset.card_sdiff_add_card_inter B A
    have : (B ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right; omega
  have hdes_abs : |(coloredDesStat w : ℝ) - (coloredDesStat (phiColored r n w) : ℝ)| ≤ 2 := by
    rw [coloredDesStat_eq_card_coloredDesSet, coloredDesStat_eq_card_coloredDesSet, abs_le]
    have h1 : (A.card : ℝ) ≤ (B.card : ℝ) + 2 := by exact_mod_cast hA_le
    have h2 : (B.card : ℝ) ≤ (A.card : ℝ) + 2 := by exact_mod_cast hB_le
    constructor <;> linarith
  have hmaj_eq : coloredMajStat w = coloredMajStat (phiColored r n w) +
      if n ∈ A then n else 0 := by
    rw [coloredMajStat_eq_sum_coloredDesSet, coloredMajStat_eq_sum_coloredDesSet,
      Nat.add_sub_cancel]
    rcases eq_or_ne n 0 with rfl | hn0
    · have h0not : 0 ∉ A := fun h ↦ by have := (Finset.mem_Icc.mp (hA_sub h)).1; omega
      simp [A, h0not]
    · have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hn_not : n ∉ A ∩ Finset.Icc 1 (n - 1) := by simp; omega
      by_cases hnA : n ∈ A
      · rw [hIcc, Finset.inter_insert_of_mem hnA, Finset.sum_insert hn_not, hinter,
          ite_eq_left_iff.mpr (fun h ↦ absurd hnA h), add_comm]
      · rw [hIcc, Finset.inter_insert_of_notMem hnA, hinter,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnA), add_zero]
  have hcol_eq : coloredColStat w =
      coloredColStat (phiColored r n w) + (coloredPermColorVec w (Fin.last n)).val := by
    rw [coloredColStat_def, coloredColStat_def, Fin.sum_univ_castSucc]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (congrArg ZMod.val (phiColored_colorVec r n w i)).symm
  have hlast_lt : (coloredPermColorVec w (Fin.last n)).val < r := ZMod.val_lt _
  have hfmaj_lo : coloredFmajStat (phiColored r n w) ≤ coloredFmajStat w := by
    rw [coloredFmajStat_eq, coloredFmajStat_eq, hmaj_eq, hcol_eq]
    have := Nat.mul_le_mul_left r (Nat.le_add_right (coloredMajStat (phiColored r n w))
      (if n ∈ A then n else 0))
    omega
  have hfmaj_hi : coloredFmajStat w ≤ coloredFmajStat (phiColored r n w) + (r * n + r) := by
    rw [coloredFmajStat_eq, coloredFmajStat_eq, hmaj_eq, hcol_eq, mul_add]
    have hite : r * (if n ∈ A then n else 0) ≤ r * n := by split_ifs <;> simp
    omega
  exact ⟨hsd, hdes_abs, hfmaj_lo, hfmaj_hi⟩

end TheoremSnrAndRemark

/-! ### Moment Agreement, Measure Pushforward, and Asymptotic Normality (`thm:coloredCLT`) -/

section ColoredCyclicCLT

private lemma avg_cyclicColoredPermsWithColors_eq_product {r n : ℕ} [NeZero r]
    (C : Finset (ZMod r)) (f : ColoredPerm r n → ℝ) :
    (∑ w ∈ cyclicColoredPermsWithColors r n C, f w) /
        ((cyclicColoredPermsWithColors r n C).card : ℝ) =
      (∑ p ∈ cyclicPerms n ×ˢ colorVecsIn r n C, f ((coloredPermEquiv r n).symm p)) /
        ((cyclicPerms n ×ˢ colorVecsIn r n C).card : ℝ) := by
  rw [cyclicColoredPermsWithColors_eq_map_product, Finset.sum_map, Finset.card_map]; rfl

private lemma avg_univ_coloredPerm_eq_product {r n : ℕ} [NeZero r] (f : ColoredPerm r n → ℝ) :
    (∑ w : ColoredPerm r n, f w) / (Fintype.card (ColoredPerm r n) : ℝ) =
      (∑ p : Equiv.Perm (Fin n) × (Fin n → ZMod r), f ((coloredPermEquiv r n).symm p)) /
        (Fintype.card (Equiv.Perm (Fin n) × (Fin n → ZMod r)) : ℝ) := by
  rw [← Equiv.sum_comp (coloredPermEquiv r n).symm, Fintype.card_congr (coloredPermEquiv r n)]

/-- For $n \ge 5$, $r \ge 1$, and any nonempty $C \subseteq \mathbb{Z}_r$, the mean and variance
of `coloredDesStat` on `cyclicColoredPermsWithColors r n C` equal those on $S_{n, r}$. -/
theorem mean_and_variance_coloredDesStat_cyclicWithColors {r n : ℕ} [NeZero r] (hn : 5 ≤ n)
    {C : Finset (ZMod r)} (hC : C.Nonempty) :
    ∫ w, (coloredDesStat w : ℝ)
        ∂(uniformFinsetMeasure (cyclicColoredPermsWithColors r n C)) =
      ∫ w, (coloredDesStat w : ℝ) ∂(uniformTypeMeasure (ColoredPerm r n)) ∧
    variance (fun w : ColoredPerm r n ↦ (coloredDesStat w : ℝ))
        (uniformFinsetMeasure (cyclicColoredPermsWithColors r n C)) =
      variance (fun w : ColoredPerm r n ↦ (coloredDesStat w : ℝ))
        (uniformTypeMeasure (ColoredPerm r n)) := by
  obtain ⟨h1, h2⟩ := cyclic_colorVecsIn_coloredPairDes_moments_eq (r := r) hn hC
  have hval : ∀ p : Equiv.Perm (Fin n) × (Fin n → ZMod r),
      (coloredDesStat ((coloredPermEquiv r n).symm p) : ℝ) = (coloredPairDes p : ℝ) := fun p ↦ by
    rw [coloredDesStat_def, (coloredPermEquiv r n).apply_symm_apply]
  refine integral_and_variance_uniformFinsetMeasure_eq_of_moments
    (cyclicColoredPermsWithColors_nonempty (by omega) hC) _ _ ?_ ?_
  · rw [avg_cyclicColoredPermsWithColors_eq_product, avg_univ_coloredPerm_eq_product]
    simpa only [hval] using h1
  · rw [avg_cyclicColoredPermsWithColors_eq_product C (fun w ↦ (coloredDesStat w : ℝ) ^ 2),
      avg_univ_coloredPerm_eq_product (fun w ↦ (coloredDesStat w : ℝ) ^ 2)]
    simpa only [hval] using h2

/-- For $n \ge 5$, $r \ge 1$, and any nonempty $C \subseteq \mathbb{Z}_r$, the mean and variance
of `coloredFmajStat` on `cyclicColoredPermsWithColors r n C` equal those on $S_{n, r}$. -/
theorem mean_and_variance_coloredFmajStat_cyclicWithColors {r n : ℕ} [NeZero r] (hn : 5 ≤ n)
    {C : Finset (ZMod r)} (hC : C.Nonempty) :
    ∫ w, (coloredFmajStat w : ℝ)
        ∂(uniformFinsetMeasure (cyclicColoredPermsWithColors r n C)) =
      ∫ w, (coloredFmajStat w : ℝ) ∂(uniformTypeMeasure (ColoredPerm r n)) ∧
    variance (fun w : ColoredPerm r n ↦ (coloredFmajStat w : ℝ))
        (uniformFinsetMeasure (cyclicColoredPermsWithColors r n C)) =
      variance (fun w : ColoredPerm r n ↦ (coloredFmajStat w : ℝ))
        (uniformTypeMeasure (ColoredPerm r n)) := by
  obtain ⟨h1, h2⟩ := cyclic_colorVecsIn_coloredPairFmaj_moments_eq (r := r) hn hC
  have hval : ∀ p : Equiv.Perm (Fin n) × (Fin n → ZMod r),
      (coloredFmajStat ((coloredPermEquiv r n).symm p) : ℝ) = (coloredPairFmaj p : ℝ) := fun p ↦ by
    rw [coloredFmajStat_def, (coloredPermEquiv r n).apply_symm_apply]
  refine integral_and_variance_uniformFinsetMeasure_eq_of_moments
    (cyclicColoredPermsWithColors_nonempty (by omega) hC) _ _ ?_ ?_
  · rw [avg_cyclicColoredPermsWithColors_eq_product, avg_univ_coloredPerm_eq_product]
    simpa only [hval] using h1
  · rw [avg_cyclicColoredPermsWithColors_eq_product C (fun w ↦ (coloredFmajStat w : ℝ) ^ 2),
      avg_univ_coloredPerm_eq_product (fun w ↦ (coloredFmajStat w : ℝ) ^ 2)]
    simpa only [hval] using h2

/-- The $|C|$-to-1 map `phiColored r n` pushes `uniformFinsetMeasure
(cyclicColoredPermsWithColors r (n + 1) C)` forward to `uniformTypeMeasure (ColoredPerm r n)`. -/
theorem map_uniformFinsetMeasure_cyclicColoredPermsWithColors_phiColored
    (r n : ℕ) [NeZero r] {C : Finset (ZMod r)} (hC : C.Nonempty) :
    (uniformFinsetMeasure (cyclicColoredPermsWithColors r (n + 1) C)).map (phiColored r n) =
      uniformTypeMeasure (ColoredPerm r n) := by
  classical
  have : IsProbabilityMeasure
      (uniformFinsetMeasure (cyclicColoredPermsWithColors r (n + 1) C)) :=
    isProbabilityMeasure_uniformFinsetMeasure
      (cyclicColoredPermsWithColors_nonempty (Nat.succ_pos n) hC)
  apply measure_eq_of_forall_real_singleton
  intro w'
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    uniformFinsetMeasure_real_apply _ MeasurableSet.of_discrete,
    uniformTypeMeasure_real_singleton]
  have hfib : ((cyclicColoredPermsWithColors r (n + 1) C).filter
      (fun w ↦ w ∈ phiColored r n ⁻¹' {w'})).card = C.card := by
    symm
    refine Finset.card_bij (fun c _ ↦ psiColored r n c w') ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff,
        mem_cyclicColoredPermsWithColors_iff, phiColored_psiColored]
      have hmem := (mem_cyclicColoredPermsWithColor_iff c _).mp
        (psiColored_mem_cyclicColoredPermsWithColor c w')
      exact ⟨⟨hmem.1, by rw [hmem.2]; exact hc⟩, rfl⟩
    · intro c₁ _ c₂ _ heq
      simpa using congrArg coloredTotalColor heq
    · intro w hw
      rw [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff,
        mem_cyclicColoredPermsWithColors_iff] at hw
      exact ⟨coloredTotalColor w, hw.1.2, by rw [← hw.2, psiColored_phiColored hw.1.1 rfl]⟩
  rw [hfib, card_cyclicColoredPermsWithColors_succ, card_coloredPerm, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, mul_assoc]
  have hCne : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  rw [div_mul_eq_div_div, div_self hCne]

private lemma tendstoInProb_zero_of_eventually_abs_le_on
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, DiscreteMeasurableSpace (Ω n)]
    {S : (n : ℕ) → Finset (Ω n)} {Y : (n : ℕ) → Ω n → ℝ} {b : ℕ → ℝ}
    (hb_le : ∀ᶠ n in atTop, ∀ ω ∈ S n, |Y n ω| ≤ b n) (hb_zero : Tendsto b atTop (𝓝 0)) :
    TendstoInProb (fun n ↦ uniformFinsetMeasure (S n)) Y (fun _ _ ↦ 0) := by
  classical
  rw [tendstoInProb_iff]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hb_le, hb_zero.eventually (gt_mem_nhds hε)] with n hle hlt
  rw [uniformFinsetMeasure_real_apply _ MeasurableSet.of_discrete]
  have hempty : (S n).filter (fun ω ↦ ω ∈ {x : Ω n | ε < |Y n x - 0|}) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ω hω
    obtain ⟨hωS, hgt⟩ := Finset.mem_filter.mp hω
    simp only [Set.mem_ofPred_eq, sub_zero] at hgt
    exact not_lt_of_ge ((hle ω hωS).trans hlt.le) hgt
  rw [hempty]; simp

/-- For any nonempty $C \subseteq \mathbb{Z}_r$, the uniform measure on
`cyclicColoredPermsWithColors r (n + 1) C` is a probability measure. -/
theorem isProbabilityMeasure_cyclicColoredPermsWithColors {r : ℕ} [NeZero r]
    {C : Finset (ZMod r)} (hC : C.Nonempty) (n : ℕ) :
    IsProbabilityMeasure (uniformFinsetMeasure (cyclicColoredPermsWithColors r (n + 1) C)) :=
  isProbabilityMeasure_uniformFinsetMeasure
    (cyclicColoredPermsWithColors_nonempty (Nat.succ_pos n) hC)

private lemma tendstoInDistribution_comp_phiColored {r : ℕ} [NeZero r] {C : Finset (ZMod r)}
    (hC : C.Nonempty) {f : (n : ℕ) → ColoredPerm r n → ℝ}
    (hf : TendstoInDistribution f atTop (id : ℝ → ℝ)
      (fun n ↦ uniformTypeMeasure (ColoredPerm r n)) (gaussianReal 0 1)) :
    have := isProbabilityMeasure_cyclicColoredPermsWithColors hC
    TendstoInDistribution (fun n w ↦ f n (phiColored r n w)) atTop (id : ℝ → ℝ)
      (fun n ↦ uniformFinsetMeasure (cyclicColoredPermsWithColors r (n + 1) C))
      (gaussianReal 0 1) := by
  have := isProbabilityMeasure_cyclicColoredPermsWithColors hC
  refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, aemeasurable_id,
    hf.tendsto.congr fun n ↦ ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.coe_mk]
  rw [← map_uniformFinsetMeasure_cyclicColoredPermsWithColors_phiColored r n hC,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl

private lemma tendsto_const_div_nat_add_one (a : ℝ) :
    Tendsto (fun n : ℕ ↦ a / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h1

private lemma tendsto_sqrt_const_div_nat_add_one (a : ℝ) :
    Tendsto (fun n : ℕ ↦ √(a / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ √(a / ((n : ℝ) + 1))) atTop (𝓝 √0) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp (tendsto_const_div_nat_add_one a)
  rwa [Real.sqrt_zero] at h

private lemma tendsto_sqrt_one {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1)) :
    Tendsto (fun n ↦ √(f n)) atTop (𝓝 1) := by
  have h : Tendsto (fun n ↦ √(f n)) atTop (𝓝 √1) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp hf
  rwa [Real.sqrt_one] at h

private lemma affine_std_eq (x y μC μU σC σU : ℝ) (hσC : σC ≠ 0) (hσU : σU ≠ 0) :
    (x - μC) / σC = (x - y) / σC + ((y - μU) / σU) * (σU / σC) + (μU - μC) / σC := by
  field_simp [hσC, hσU]; ring

/-- Standardized central limit theorem for `coloredDesStat` on cyclic colored permutations in
$S_{n + 1, r}$ with colors in any nonempty $C \subseteq \mathbb{Z}_r$
(`\label{thm:coloredCLT}`, `main.tex:1272-1274`). -/
theorem tendstoInDistribution_coloredDesStat_cyclicWithColors {r : ℕ} [NeZero r]
    {C : Finset (ZMod r)} (hC : C.Nonempty) :
    have := isProbabilityMeasure_cyclicColoredPermsWithColors hC
    TendstoInDistribution
      (fun (n : ℕ) (w : ColoredPerm r (n + 1)) ↦
        ((coloredDesStat w : ℝ) -
          ∫ v, (coloredDesStat v : ℝ)
            ∂(uniformFinsetMeasure (cyclicColoredPermsWithColors r (n + 1) C))) /
          √(variance (fun v : ColoredPerm r (n + 1) ↦ (coloredDesStat v : ℝ))
            (uniformFinsetMeasure (cyclicColoredPermsWithColors r (n + 1) C))))
      atTop (id : ℝ → ℝ)
      (fun n ↦ uniformFinsetMeasure (cyclicColoredPermsWithColors r (n + 1) C))
      (gaussianReal 0 1) := by
  have := isProbabilityMeasure_cyclicColoredPermsWithColors hC
  let P : (n : ℕ) → Measure (ColoredPerm r (n + 1)) :=
    fun n ↦ uniformFinsetMeasure (cyclicColoredPermsWithColors r (n + 1) C)
  let μC : ℕ → ℝ := fun n ↦ ∫ v, (coloredDesStat v : ℝ) ∂(P n)
  let vC : ℕ → ℝ := fun n ↦ variance (fun v : ColoredPerm r (n + 1) ↦ (coloredDesStat v : ℝ)) (P n)
  let μU : ℕ → ℝ := fun n ↦
    ∫ v : ColoredPerm r n, (coloredDesStat v : ℝ) ∂(uniformTypeMeasure (ColoredPerm r n))
  let vU : ℕ → ℝ := fun n ↦
    variance (fun v : ColoredPerm r n ↦ (coloredDesStat v : ℝ))
      (uniformTypeMeasure (ColoredPerm r n))
  let A : (n : ℕ) → ColoredPerm r (n + 1) → ℝ := fun n w ↦
    ((coloredDesStat w : ℝ) - (coloredDesStat (phiColored r n w) : ℝ)) / √(vC n)
  let B : (n : ℕ) → ColoredPerm r (n + 1) → ℝ := fun n w ↦
    ((coloredDesStat (phiColored r n w) : ℝ) - μU n) / √(vU n)
  let s : ℕ → ℝ := fun n ↦ √(vU n) / √(vC n)
  let c : ℕ → ℝ := fun n ↦ (μU n - μC n) / √(vC n)
  have hB : TendstoInDistribution B atTop (id : ℝ → ℝ) P (gaussianReal 0 1) :=
    tendstoInDistribution_comp_phiColored hC (tendstoInDistribution_coloredDesStat_standardized r)
  have hmom : ∀ n : ℕ, 4 ≤ n →
      μC n = ((n : ℝ) / 2 + ((r - 1 : ℕ) : ℝ) / (r : ℝ)) ∧
      μU n = (((n - 1 : ℕ) : ℝ) / 2 + ((r - 1 : ℕ) : ℝ) / (r : ℝ)) ∧
      vC n = ((n : ℝ) + 2) / 12 ∧
      vU n = ((n : ℝ) + 1) / 12 := fun n hn ↦ by
    obtain ⟨hm, hv⟩ := mean_and_variance_coloredDesStat_cyclicWithColors (r := r) (n := n + 1)
      (by omega) hC
    refine ⟨?_, mean_coloredDesStat (by omega), ?_, variance_coloredDesStat (by omega)⟩
    · rw [show μC n = _ from hm, mean_coloredDesStat (by omega)]; simp
    · rw [show vC n = _ from hv, variance_coloredDesStat (by omega)]; push_cast; ring
  have hA : TendstoInProb P A (fun _ _ ↦ 0) := by
    refine tendstoInProb_zero_of_eventually_abs_le_on
      (S := fun n ↦ cyclicColoredPermsWithColors r (n + 1) C) ?_
      (tendsto_sqrt_const_div_nat_add_one 48)
    filter_upwards [eventually_ge_atTop 4] with n hn w hw
    have hvC : vC n = ((n : ℝ) + 2) / 12 := (hmom n hn).2.2.1
    have hdiff : |(coloredDesStat w : ℝ) - (coloredDesStat (phiColored r n w) : ℝ)| ≤ 2 :=
      (remark_colored_des_diff ((mem_cyclicColoredPerms_iff w).mpr
        ((mem_cyclicColoredPermsWithColors_iff C w).mp hw).1)).2.1
    have hpos : 0 < √(((n : ℝ) + 2) / 12) := Real.sqrt_pos.mpr (by positivity)
    rw [show A n w = ((coloredDesStat w : ℝ) - (coloredDesStat (phiColored r n w) : ℝ)) /
        √(((n : ℝ) + 2) / 12) by simp [A, hvC], abs_div, abs_of_pos hpos]
    calc
      |(coloredDesStat w : ℝ) - (coloredDesStat (phiColored r n w) : ℝ)| /
          √(((n : ℝ) + 2) / 12)
        ≤ 2 / √(((n : ℝ) + 2) / 12) := div_le_div_of_nonneg_right hdiff hpos.le
      _ = √(48 / ((n : ℝ) + 2)) := by
          rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)], ← Real.sqrt_div (by norm_num)]
          congr 1; field_simp; ring
      _ ≤ √(48 / ((n : ℝ) + 1)) := Real.sqrt_le_sqrt
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
  have hs : Tendsto s atTop (𝓝 1) := by
    have hratio : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / ((n : ℝ) + 2))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_div_nat_add_one 1)
      rw [sub_zero] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
        (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
      · rw [sub_div' (by positivity : ((n : ℝ) + 1) ≠ 0),
          div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      · exact (div_le_one (by positivity)).mpr (by linarith)
    refine (tendsto_sqrt_one hratio).congr' ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    obtain ⟨_, _, hvC, hvU⟩ := hmom n hn
    simp only [s, hvU, hvC, ← Real.sqrt_div (by positivity : 0 ≤ ((n : ℝ) + 1) / 12)]
    congr 1; field_simp
  have hc : Tendsto c atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_sqrt_const_div_nat_add_one 3)
    filter_upwards [eventually_ge_atTop 4] with n hn
    obtain ⟨hμC, hμU, hvC, _⟩ := hmom n hn
    have hsub : μU n - μC n = -(1 / 2) := by
      rw [hμU, hμC, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    have hpos : 0 < √(((n : ℝ) + 2) / 12) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.norm_eq_abs, show c n = -(1 / 2) / √(((n : ℝ) + 2) / 12) by simp [c, hsub, hvC],
      abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hpos]
    calc
      (1 / 2 : ℝ) / √(((n : ℝ) + 2) / 12)
        = √(3 / ((n : ℝ) + 2)) := by
          rw [show (1 / 2 : ℝ) = √(1 / 4) by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)], ← Real.sqrt_div (by norm_num)]
          congr 1; field_simp; ring
      _ ≤ √(3 / ((n : ℝ) + 1)) := Real.sqrt_le_sqrt
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
  refine tendstoInDistribution_of_eventually_affine_slutsky
    (fun _ ↦ Measurable.of_discrete.aemeasurable) (fun _ ↦ Measurable.of_discrete.aemeasurable)
    ?_ hA hB hs hc
  filter_upwards [eventually_ge_atTop 4] with n hn w
  obtain ⟨_, _, hvC, hvU⟩ := hmom n hn
  exact affine_std_eq _ _ (μC n) (μU n) (√(vC n)) (√(vU n))
    (Real.sqrt_pos.mpr (by rw [hvC]; positivity)).ne'
    (Real.sqrt_pos.mpr (by rw [hvU]; positivity)).ne'

private lemma fmaj_var_lower_bound {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (r : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 3 / 72 ≤
      ((r : ℝ) ^ 2 * ((n : ℝ) + 1) * (((n : ℝ) + 1) + 1) *
        (2 * ((n : ℝ) + 1) + 1) - 6 * ((n : ℝ) + 1)) / 72 := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have h1 : (0 : ℝ) ≤ (r : ℝ) ^ 2 * ((n : ℝ) ^ 2 + 5 * (n : ℝ) + 5) - 6 := by nlinarith
  have h2 : (0 : ℝ) ≤ ((n : ℝ) + 1) * ((r : ℝ) ^ 2 * ((n : ℝ) ^ 2 + 5 * (n : ℝ) + 5) - 6) :=
    mul_nonneg (by linarith) h1
  have hdiff : ((r : ℝ) ^ 2 * ((n : ℝ) + 1) * (((n : ℝ) + 1) + 1) * (2 * ((n : ℝ) + 1) + 1) -
      6 * ((n : ℝ) + 1)) / 72 - (r : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 3 / 72 =
      ((n : ℝ) + 1) * ((r : ℝ) ^ 2 * ((n : ℝ) ^ 2 + 5 * (n : ℝ) + 5) - 6) / 72 := by ring
  linarith

/-- Standardized central limit theorem for `coloredFmajStat` on cyclic colored permutations in
$S_{n + 1, r}$ with colors in any nonempty $C \subseteq \mathbb{Z}_r$
(`\label{thm:coloredCLT}`, `main.tex:1272-1274`). -/
theorem tendstoInDistribution_coloredFmajStat_cyclicWithColors {r : ℕ} [NeZero r]
    {C : Finset (ZMod r)} (hC : C.Nonempty) :
    have := isProbabilityMeasure_cyclicColoredPermsWithColors hC
    TendstoInDistribution
      (fun (n : ℕ) (w : ColoredPerm r (n + 1)) ↦
        ((coloredFmajStat w : ℝ) -
          ∫ v, (coloredFmajStat v : ℝ)
            ∂(uniformFinsetMeasure (cyclicColoredPermsWithColors r (n + 1) C))) /
          √(variance (fun v : ColoredPerm r (n + 1) ↦ (coloredFmajStat v : ℝ))
            (uniformFinsetMeasure (cyclicColoredPermsWithColors r (n + 1) C))))
      atTop (id : ℝ → ℝ)
      (fun n ↦ uniformFinsetMeasure (cyclicColoredPermsWithColors r (n + 1) C))
      (gaussianReal 0 1) := by
  have := isProbabilityMeasure_cyclicColoredPermsWithColors hC
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  let P : (n : ℕ) → Measure (ColoredPerm r (n + 1)) :=
    fun n ↦ uniformFinsetMeasure (cyclicColoredPermsWithColors r (n + 1) C)
  let μC : ℕ → ℝ := fun n ↦ ∫ v, (coloredFmajStat v : ℝ) ∂(P n)
  let vC : ℕ → ℝ := fun n ↦
    variance (fun v : ColoredPerm r (n + 1) ↦ (coloredFmajStat v : ℝ)) (P n)
  let μU : ℕ → ℝ := fun n ↦
    ∫ v : ColoredPerm r n, (coloredFmajStat v : ℝ) ∂(uniformTypeMeasure (ColoredPerm r n))
  let vU : ℕ → ℝ := fun n ↦
    variance (fun v : ColoredPerm r n ↦ (coloredFmajStat v : ℝ))
      (uniformTypeMeasure (ColoredPerm r n))
  let A : (n : ℕ) → ColoredPerm r (n + 1) → ℝ := fun n w ↦
    ((coloredFmajStat w : ℝ) - (coloredFmajStat (phiColored r n w) : ℝ)) / √(vC n)
  let B : (n : ℕ) → ColoredPerm r (n + 1) → ℝ := fun n w ↦
    ((coloredFmajStat (phiColored r n w) : ℝ) - μU n) / √(vU n)
  let s : ℕ → ℝ := fun n ↦ √(vU n) / √(vC n)
  let c : ℕ → ℝ := fun n ↦ (μU n - μC n) / √(vC n)
  have hB : TendstoInDistribution B atTop (id : ℝ → ℝ) P (gaussianReal 0 1) :=
    tendstoInDistribution_comp_phiColored hC (tendstoInDistribution_coloredFmajStat_standardized r)
  have hmom : ∀ n : ℕ, 4 ≤ n →
      μC n = ((r : ℝ) * ((n : ℝ) + 1) * (((n : ℝ) + 1) + 1) - 2 * ((n : ℝ) + 1)) / 4 ∧
      μU n = ((r : ℝ) * (n : ℝ) * ((n : ℝ) + 1) - 2 * (n : ℝ)) / 4 ∧
      vC n = ((r : ℝ) ^ 2 * ((n : ℝ) + 1) * (((n : ℝ) + 1) + 1) *
        (2 * ((n : ℝ) + 1) + 1) - 6 * ((n : ℝ) + 1)) / 72 ∧
      vU n = ((r : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) - 6 * (n : ℝ)) / 72 :=
    fun n hn ↦ by
      obtain ⟨hm, hv⟩ := mean_and_variance_coloredFmajStat_cyclicWithColors (r := r) (n := n + 1)
        (by omega) hC
      refine ⟨?_, mean_coloredFmajStat n, ?_, variance_coloredFmajStat n⟩
      · rw [show μC n = _ from hm, mean_coloredFmajStat (n + 1)]; push_cast; rfl
      · rw [show vC n = _ from hv, variance_coloredFmajStat (n + 1)]; push_cast; rfl
  have hvC_lb : ∀ n : ℕ, 4 ≤ n → (r : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 3 / 72 ≤ vC n := fun n hn ↦ by
    rw [(hmom n hn).2.2.1]; exact fmaj_var_lower_bound hr (by omega)
  have hvU_pos : ∀ n : ℕ, 4 ≤ n → 0 < vU n := fun n hn ↦ by
    rw [(hmom n hn).2.2.2]
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    have hprod_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by positivity
    have h1 : (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) ≤
        (r : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) :=
      le_mul_of_one_le_left hprod_pos.le hr2
    have h2 : 6 * (n : ℝ) < (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
      have : (6 : ℝ) < ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by nlinarith
      nlinarith
    have h3 : (r : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) =
        (r : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by ring
    linarith
  have hratio_bd : ∀ n : ℕ, 4 ≤ n →
      (r : ℝ) * ((n : ℝ) + 1) / √(vC n) ≤ √(72 / ((n : ℝ) + 1)) := fun n hn ↦ by
    have hlb := hvC_lb n hn
    have hlb_pos : 0 < (r : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 3 / 72 := by positivity
    calc
      (r : ℝ) * ((n : ℝ) + 1) / √(vC n)
        ≤ (r : ℝ) * ((n : ℝ) + 1) / √((r : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 3 / 72) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hlb_pos)
            (Real.sqrt_le_sqrt hlb)
      _ = √(72 / ((n : ℝ) + 1)) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ (r : ℝ) * ((n : ℝ) + 1)),
            ← Real.sqrt_div (by positivity)]
          congr 1; field_simp
  have hA : TendstoInProb P A (fun _ _ ↦ 0) := by
    refine tendstoInProb_zero_of_eventually_abs_le_on
      (S := fun n ↦ cyclicColoredPermsWithColors r (n + 1) C) ?_
      (tendsto_sqrt_const_div_nat_add_one 72)
    filter_upwards [eventually_ge_atTop 4] with n hn w hw
    have hrmk := remark_colored_des_diff ((mem_cyclicColoredPerms_iff w).mpr
      ((mem_cyclicColoredPermsWithColors_iff C w).mp hw).1)
    have hlo : (coloredFmajStat (phiColored r n w) : ℝ) ≤ (coloredFmajStat w : ℝ) := by
      exact_mod_cast hrmk.2.2.1
    have hhi : (coloredFmajStat w : ℝ) ≤
        (coloredFmajStat (phiColored r n w) : ℝ) + (r : ℝ) * ((n : ℝ) + 1) := by
      have hcast : (coloredFmajStat w : ℝ) ≤
          (coloredFmajStat (phiColored r n w) : ℝ) + ((r * n + r : ℕ) : ℝ) := by
        exact_mod_cast hrmk.2.2.2
      push_cast at hcast; linarith
    have hvC_pos : 0 < √(vC n) := Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (hvC_lb n hn))
    rw [show A n w = ((coloredFmajStat w : ℝ) - (coloredFmajStat (phiColored r n w) : ℝ)) /
        √(vC n) by rfl, abs_div, abs_of_pos hvC_pos, abs_of_nonneg (by linarith)]
    exact (div_le_div_of_nonneg_right (by linarith) hvC_pos.le).trans (hratio_bd n hn)
  have hs : Tendsto s atTop (𝓝 1) := by
    have hratio : Tendsto (fun n : ℕ ↦ vU n / vC n) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - 6 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_div_nat_add_one 6)
      rw [sub_zero] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 4] with n hn
        obtain ⟨_, _, hvC, hvU⟩ := hmom n hn
        have hlb := hvC_lb n hn
        have hvC_pos : 0 < vC n := lt_of_lt_of_le (by positivity) hlb
        have hsub : vC n - vU n ≤ (r : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 / 12 := by
          rw [hvC, hvU]; ring_nf; linarith
        have hquot : (vC n - vU n) / vC n ≤ 6 / ((n : ℝ) + 1) := by
          calc
            (vC n - vU n) / vC n
              ≤ ((r : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 / 12) / ((r : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 3 / 72) :=
                div_le_div₀ (by positivity) hsub (by positivity) hlb
            _ = 6 / ((n : ℝ) + 1) := by field_simp; ring
        have hsplit : vU n / vC n = 1 - (vC n - vU n) / vC n := by
          field_simp [hvC_pos.ne']; ring
        linarith
      · filter_upwards [eventually_ge_atTop 4] with n hn
        obtain ⟨_, _, hvC, hvU⟩ := hmom n hn
        have hvC_pos : 0 < vC n := lt_of_lt_of_le (by positivity) (hvC_lb n hn)
        have hle : vU n ≤ vC n := by
          rw [hvC, hvU]
          have hdiff : ((r : ℝ) ^ 2 * ((n : ℝ) + 1) * (((n : ℝ) + 1) + 1) *
              (2 * ((n : ℝ) + 1) + 1) - 6 * ((n : ℝ) + 1)) / 72 -
              ((r : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) - 6 * (n : ℝ)) / 72 =
              ((r : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 - 1) / 12 := by ring
          have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
          nlinarith
        exact (div_le_one hvC_pos).mpr hle
    refine (tendsto_sqrt_one hratio).congr' ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    exact Real.sqrt_div (hvU_pos n hn).le (vC n)
  have hc : Tendsto c atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_sqrt_const_div_nat_add_one 72)
    filter_upwards [eventually_ge_atTop 4] with n hn
    obtain ⟨hμC, hμU, _, _⟩ := hmom n hn
    have hvC_pos : 0 < √(vC n) := Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (hvC_lb n hn))
    have hdiff : μC n - μU n = ((r : ℝ) * ((n : ℝ) + 1) - 1) / 2 := by rw [hμC, hμU]; ring
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have habs : |μU n - μC n| ≤ (r : ℝ) * ((n : ℝ) + 1) := by
      rw [abs_sub_comm, hdiff, abs_of_nonneg (by nlinarith)]; nlinarith
    rw [Real.norm_eq_abs, show c n = (μU n - μC n) / √(vC n) by rfl, abs_div,
      abs_of_pos hvC_pos]
    exact (div_le_div_of_nonneg_right habs hvC_pos.le).trans (hratio_bd n hn)
  refine tendstoInDistribution_of_eventually_affine_slutsky
    (fun _ ↦ Measurable.of_discrete.aemeasurable) (fun _ ↦ Measurable.of_discrete.aemeasurable)
    ?_ hA hB hs hc
  filter_upwards [eventually_ge_atTop 4] with n hn w
  exact affine_std_eq _ _ (μC n) (μU n) (√(vC n)) (√(vU n))
    (Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (hvC_lb n hn))).ne'
    (Real.sqrt_pos.mpr (hvU_pos n hn)).ne'

/-- **Theorem B.3 (`\label{thm:coloredCLT}`, `main.tex:1272-1274`)**: for any $r \ge 1$ and any
nonempty $C \subseteq \mathbb{Z}_r$, both the standardized descent statistic and the standardized
flag major index statistic on cyclic permutations in $S_{n + 1, r}$ with colors in $C$ converge in
distribution to the standard normal distribution `gaussianReal 0 1`. -/
theorem thm_coloredCLT {r : ℕ} [NeZero r] {C : Finset (ZMod r)} (hC : C.Nonempty) :
    have := isProbabilityMeasure_cyclicColoredPermsWithColors hC
    TendstoInDistribution
      (fun (n : ℕ) (w : ColoredPerm r (n + 1)) ↦
        ((coloredDesStat w : ℝ) -
          ∫ v, (coloredDesStat v : ℝ)
            ∂(uniformFinsetMeasure (cyclicColoredPermsWithColors r (n + 1) C))) /
          √(variance (fun v : ColoredPerm r (n + 1) ↦ (coloredDesStat v : ℝ))
            (uniformFinsetMeasure (cyclicColoredPermsWithColors r (n + 1) C))))
      atTop (id : ℝ → ℝ)
      (fun n ↦ uniformFinsetMeasure (cyclicColoredPermsWithColors r (n + 1) C))
      (gaussianReal 0 1) ∧
    TendstoInDistribution
      (fun (n : ℕ) (w : ColoredPerm r (n + 1)) ↦
        ((coloredFmajStat w : ℝ) -
          ∫ v, (coloredFmajStat v : ℝ)
            ∂(uniformFinsetMeasure (cyclicColoredPermsWithColors r (n + 1) C))) /
          √(variance (fun v : ColoredPerm r (n + 1) ↦ (coloredFmajStat v : ℝ))
            (uniformFinsetMeasure (cyclicColoredPermsWithColors r (n + 1) C))))
      atTop (id : ℝ → ℝ)
      (fun n ↦ uniformFinsetMeasure (cyclicColoredPermsWithColors r (n + 1) C))
      (gaussianReal 0 1) :=
  ⟨tendstoInDistribution_coloredDesStat_cyclicWithColors hC,
    tendstoInDistribution_coloredFmajStat_cyclicWithColors hC⟩

end ColoredCyclicCLT

end Papers.arxiv_2508_02432
