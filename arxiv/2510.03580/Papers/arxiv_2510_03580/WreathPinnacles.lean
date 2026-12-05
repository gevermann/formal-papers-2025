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

public import PaperLib.Combinatorics.PermutationPattern.TopStatistics
public import Papers.arxiv_2510_03580.EquivariantWreath

/-!
# Wreath Pinnacles, Admissible Pinnacle Sets, and Sub-Alphabet Standardization

Wreath peak predicate `EquivariantWreathPerm.IsPeakAt`, pinnacle set `EquivariantWreathPerm.pin`,
admissible pinnacle finsets `apsFinset` ($\APS_d(m, n)$) and `apsAllFinset` ($\APS(m, n)$), the
$m = 1$ bridge to `Equiv.Perm.peakValSet`, and order-preserving sub-alphabet standardization
`standardizeFinset`, formalized under standard Lean axioms.

## Main declarations

- `EquivariantWreathPerm.IsPeakAt`, `EquivariantWreathPerm.pin`, `apsFinset`, `apsAllFinset`.
- `finOrderIsoWreathElemOne`, `pin_permMulEquivOne_eq_peakValSet`, `apsTypeFinset`,
  `apsTypeFinsetEquivApsFinsetOne`, `card_apsFinset_one`.
- `subFinOrderIso`, `subAlphabetOrderIso`, `standardizeElem`, `standardizeFinset`,
  `mem_wNormSet_standardizeFinset_iff`, `piSlice_standardizeFinset`.

## Source correspondence

Corresponds to Section 2 of `Arxiv.tex` (`arXiv:2510.03580`,
lines 197–220, 649–715; `\label{def:APS}`, `\label{eq:APSfiltration}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

open ComplexReflectionGroup

section PinnaclesAndAdmissibility

namespace EquivariantWreathPerm

/-- `w : EquivariantWreathPerm m n` has a pinnacle at position `i : Fin n` when `0 < i.val`,
`i.val + 1 < n`, and $w(i - 1) \prec w(i) \succ w(i + 1)$ in `WreathElem m n`. -/
def IsPeakAt {m n : ℕ} (hm : 0 < m) (w : EquivariantWreathPerm m n) (i : Fin n) : Prop :=
  0 < i.val ∧ ∃ h : i.val + 1 < n,
    w.1 (WreathElem.baseElem hm ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) <
      w.1 (WreathElem.baseElem hm i) ∧
    w.1 (WreathElem.baseElem hm ⟨i.val + 1, h⟩) < w.1 (WreathElem.baseElem hm i)

@[simp, grind =] theorem isPeakAt_iff {m n : ℕ} (hm : 0 < m) (w : EquivariantWreathPerm m n)
    (i : Fin n) :
    IsPeakAt hm w i ↔
      0 < i.val ∧ ∃ h : i.val + 1 < n,
        w.1 (WreathElem.baseElem hm ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) <
          w.1 (WreathElem.baseElem hm i) ∧
        w.1 (WreathElem.baseElem hm ⟨i.val + 1, h⟩) < w.1 (WreathElem.baseElem hm i) := Iff.rfl

/-- Decidability of `EquivariantWreathPerm.IsPeakAt hm w i`. -/
noncomputable instance instDecidablePredIsPeakAt {m n : ℕ} (hm : 0 < m)
    (w : EquivariantWreathPerm m n) (i : Fin n) : Decidable (IsPeakAt hm w i) :=
  if h1 : 0 < i.val then
    if h2 : i.val + 1 < n then
      decidable_of_iff
        (w.1 (WreathElem.baseElem hm ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) <
          w.1 (WreathElem.baseElem hm i) ∧
        w.1 (WreathElem.baseElem hm ⟨i.val + 1, h2⟩) < w.1 (WreathElem.baseElem hm i))
        ⟨fun h ↦ ⟨h1, h2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    else isFalse fun ⟨_, h2', _⟩ ↦ h2 h2'
  else isFalse fun ⟨h1', _⟩ ↦ h1 h1'

/-- The pinnacle set $\Pin(w) \subseteq I_n^m$ of `w : EquivariantWreathPerm m n`. -/
noncomputable def pin {m n : ℕ} (hm : 0 < m) (w : EquivariantWreathPerm m n) :
    Finset (WreathElem m n) :=
  (Finset.univ.filter fun i : Fin n ↦ IsPeakAt hm w i).image fun i ↦ w.1 (WreathElem.baseElem hm i)

theorem pin_def {m n : ℕ} (hm : 0 < m) (w : EquivariantWreathPerm m n) :
    pin hm w = (Finset.univ.filter fun i : Fin n ↦ IsPeakAt hm w i).image
      fun i ↦ w.1 (WreathElem.baseElem hm i) := rfl

@[simp, grind =] theorem mem_pin_iff {m n : ℕ} (hm : 0 < m) (w : EquivariantWreathPerm m n)
    (z : WreathElem m n) :
    z ∈ pin hm w ↔ ∃ i : Fin n, IsPeakAt hm w i ∧ w.1 (WreathElem.baseElem hm i) = z := by
  simp [pin_def]

@[simp] theorem pin_one {m n : ℕ} (hm : 0 < m) : pin hm (1 : EquivariantWreathPerm m n) = ∅ := by
  ext z
  simp only [mem_pin_iff, Finset.notMem_empty, iff_false, not_exists, not_and]
  rintro i ⟨_, _, hlt1, -⟩
  change WreathElem.baseElem hm ⟨i.val - 1, _⟩ < WreathElem.baseElem hm i at hlt1
  rw [WreathElem.baseElem_def, WreathElem.baseElem_def, WreathElem.mk_lt_mk_iff hm] at hlt1
  rcases hlt1 with hlt | ⟨_, hlt⟩
  · exact False.elim (lt_irrefl _ hlt)
  · change i.val < i.val - 1 at hlt; omega

end EquivariantWreathPerm

/-- The finset $\APS_d(m, n)$ of admissible pinnacle sets of `EquivariantWreathPerm m n` of
cardinality at most `d`. -/
noncomputable def apsFinset (m n d : ℕ) : Finset (Finset (WreathElem m n)) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun P : Finset (WreathElem m n) ↦
    ∃ hm : 0 < m, P.card ≤ d ∧ ∃ w : EquivariantWreathPerm m n, EquivariantWreathPerm.pin hm w = P

theorem apsFinset_def (m n d : ℕ) :
    apsFinset m n d =
      (let _ := Classical.propDecidable
      Finset.univ.filter fun P : Finset (WreathElem m n) ↦
        ∃ hm : 0 < m, P.card ≤ d ∧ ∃ w : EquivariantWreathPerm m n,
          EquivariantWreathPerm.pin hm w = P) := rfl

@[simp, grind =] theorem mem_apsFinset_iff {m n d : ℕ} {P : Finset (WreathElem m n)} :
    P ∈ apsFinset m n d ↔
      ∃ hm : 0 < m, P.card ≤ d ∧ ∃ w : EquivariantWreathPerm m n,
        EquivariantWreathPerm.pin hm w = P := by classical simp [apsFinset]

/-- Monotonicity $\APS_{d_1}(m, n) \subseteq \APS_{d_2}(m, n)$ for $d_1 \le d_2$. -/
theorem apsFinset_mono {m n d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) : apsFinset m n d₁ ⊆ apsFinset m n d₂ :=
  fun _ hP ↦ let ⟨hm, hcard, w, hw⟩ := mem_apsFinset_iff.mp hP
    mem_apsFinset_iff.mpr ⟨hm, hcard.trans hd, w, hw⟩

/-- The empty set is always admissible in `apsFinset m n d` whenever `0 < m`. -/
theorem empty_mem_apsFinset {m n d : ℕ} (hm : 0 < m) :
    (∅ : Finset (WreathElem m n)) ∈ apsFinset m n d :=
  mem_apsFinset_iff.mpr ⟨hm, by simp, 1, EquivariantWreathPerm.pin_one hm⟩

/-- The finset $\APS(m, n) = \APS_{mn}(m, n)$ of all admissible pinnacle sets of
`EquivariantWreathPerm m n`. -/
noncomputable def apsAllFinset (m n : ℕ) : Finset (Finset (WreathElem m n)) :=
  apsFinset m n (m * n)

theorem apsAllFinset_def (m n : ℕ) : apsAllFinset m n = apsFinset m n (m * n) := rfl

@[simp, grind =] theorem mem_apsAllFinset_iff {m n : ℕ} {P : Finset (WreathElem m n)} :
    P ∈ apsAllFinset m n ↔
      ∃ hm : 0 < m, ∃ w : EquivariantWreathPerm m n, EquivariantWreathPerm.pin hm w = P := by
  rw [apsAllFinset_def, mem_apsFinset_iff]
  refine exists_congr fun hm ↦ ?_
  have hnz : NeZero m := ⟨hm.ne'⟩
  have hle : P.card ≤ m * n := (Finset.card_le_univ P).trans_eq (WreathElem.card_wreathElem m n)
  exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨hle, hw⟩⟩

/-- Filtration inclusion $\APS_d(m, n) \subseteq \APS(m, n)$. -/
theorem apsFinset_subset_apsAllFinset (m n d : ℕ) : apsFinset m n d ⊆ apsAllFinset m n :=
  fun _ hP ↦ let ⟨hm, _, w, hw⟩ := mem_apsFinset_iff.mp hP
    mem_apsAllFinset_iff.mpr ⟨hm, w, hw⟩

/-- Order isomorphism `Fin n ≃o WreathElem 1 n` reversing coordinates via
`y ↦ baseElem _ y.rev`. -/
noncomputable def finOrderIsoWreathElemOne (n : ℕ) : Fin n ≃o WreathElem 1 n where
  toFun y := WreathElem.baseElem Nat.one_pos y.rev
  invFun z := z.coordOf.rev
  left_inv y := by simp
  right_inv z := by
    simp only [WreathElem.baseElem_def, Fin.rev_rev]
    have hexp : z.expOf = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
    rw [← hexp, WreathElem.mk_expOf_coordOf Nat.one_pos]
  map_rel_iff' {y₁ y₂} := by
    change WreathElem.baseElem Nat.one_pos y₁.rev ≤ WreathElem.baseElem Nat.one_pos y₂.rev ↔
      y₁ ≤ y₂
    rw [WreathElem.baseElem_def, WreathElem.baseElem_def, WreathElem.mk_le_mk_iff Nat.one_pos]
    simp [Fin.rev_le_rev]

@[simp, grind =] theorem finOrderIsoWreathElemOne_apply (n : ℕ) (y : Fin n) :
    finOrderIsoWreathElemOne n y = WreathElem.baseElem Nat.one_pos y.rev := rfl

@[simp, grind =] theorem finOrderIsoWreathElemOne_symm_apply (n : ℕ) (z : WreathElem 1 n) :
    (finOrderIsoWreathElemOne n).symm z = z.coordOf.rev := rfl

private lemma isPeakAt_permMulEquivOne_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    EquivariantWreathPerm.IsPeakAt Nat.one_pos (permMulEquivEquivariantWreathPermOne n σ) i ↔
      σ.IsPeakAt i.rev := by
  rw [EquivariantWreathPerm.isPeakAt_iff, Equiv.Perm.isPeakAt_iff]
  simp only [permMulEquivEquivariantWreathPermOne_apply_baseElem, ← finOrderIsoWreathElemOne_apply]
  have hlt1 : 0 < i.val ↔ i.rev.val + 1 < n := by simp only [Fin.val_rev]; omega
  refine ⟨fun ⟨h1, h2, ha, hb⟩ ↦ ?_, fun ⟨h1, h2, ha, hb⟩ ↦ ?_⟩
  · have h1' : i.rev.val + 1 < n := hlt1.mp h1
    have h2' : 0 < i.rev.val := by simp only [Fin.val_rev]; omega
    have hrev1 : (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin n).rev =
        ⟨i.rev.val + 1, h1'⟩ := Fin.ext (by simp only [Fin.val_rev]; omega)
    have hrev2 : (⟨i.val + 1, h2⟩ : Fin n).rev =
        ⟨i.rev.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.rev.isLt⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    rw [hrev1, (finOrderIsoWreathElemOne n).lt_iff_lt] at ha
    rw [hrev2, (finOrderIsoWreathElemOne n).lt_iff_lt] at hb
    exact ⟨h2', h1', hb, ha⟩
  · have h1' : 0 < i.val := hlt1.mpr h2
    have h2' : i.val + 1 < n := by simp only [Fin.val_rev] at h1; omega
    have hrev1 : (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin n).rev =
        ⟨i.rev.val + 1, h2⟩ := Fin.ext (by simp only [Fin.val_rev]; omega)
    have hrev2 : (⟨i.val + 1, h2'⟩ : Fin n).rev =
        ⟨i.rev.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.rev.isLt⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    refine ⟨h1', h2', ?_, ?_⟩
    · rw [hrev1, (finOrderIsoWreathElemOne n).lt_iff_lt]; exact hb
    · rw [hrev2, (finOrderIsoWreathElemOne n).lt_iff_lt]; exact ha

/-- Type $A$ pinnacle-set correspondence at `m = 1`:
`y.rev` as a base element lies in `pin` of `permMulEquivEquivariantWreathPermOne n σ` iff
`y ∈ σ.peakValSet`. -/
theorem pin_permMulEquivOne_eq_peakValSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : Fin n) :
    WreathElem.baseElem Nat.one_pos y.rev ∈
      EquivariantWreathPerm.pin Nat.one_pos (permMulEquivEquivariantWreathPermOne n σ) ↔
      y ∈ σ.peakValSet := by
  rw [EquivariantWreathPerm.mem_pin_iff, Equiv.Perm.mem_peakValSet_iff]
  refine ⟨fun ⟨i, hi, heq⟩ ↦ ?_, fun ⟨k, hk, heq⟩ ↦ ?_⟩
  · refine ⟨i.rev, (isPeakAt_permMulEquivOne_iff σ i).mp hi, ?_⟩
    rw [permMulEquivEquivariantWreathPermOne_apply_baseElem] at heq
    have hcoord := congrArg WreathElem.coordOf heq
    simpa only [WreathElem.coordOf_baseElem, Fin.rev_inj] using hcoord
  · refine ⟨k.rev, (isPeakAt_permMulEquivOne_iff σ k.rev).mpr (by simpa using hk), ?_⟩
    rw [permMulEquivEquivariantWreathPermOne_apply_baseElem, Fin.rev_rev, heq]

/-- Type $A$ admissible pinnacle sets of `Equiv.Perm (Fin n)` of cardinality at most `d`. -/
def apsTypeFinset (n d : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun P : Finset (Fin n) ↦
    P.card ≤ d ∧ ∃ σ : Equiv.Perm (Fin n), σ.peakValSet = P

theorem apsTypeFinset_def (n d : ℕ) :
    apsTypeFinset n d =
      Finset.univ.filter fun P : Finset (Fin n) ↦
        P.card ≤ d ∧ ∃ σ : Equiv.Perm (Fin n), σ.peakValSet = P := rfl

@[simp, grind =] theorem mem_apsTypeFinset_iff {n d : ℕ} {P : Finset (Fin n)} :
    P ∈ apsTypeFinset n d ↔ P.card ≤ d ∧ ∃ σ : Equiv.Perm (Fin n), σ.peakValSet = P := by
  simp [apsTypeFinset_def]

private lemma map_finOrderIsoWreathElemOne_pin {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.peakValSet.map (finOrderIsoWreathElemOne n).toEquiv.toEmbedding =
      EquivariantWreathPerm.pin Nat.one_pos (permMulEquivEquivariantWreathPermOne n σ) := by
  ext z
  rw [Finset.mem_map]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩
    change finOrderIsoWreathElemOne n y ∈ _
    rw [finOrderIsoWreathElemOne_apply]
    exact (pin_permMulEquivOne_eq_peakValSet σ y).mpr hy
  · refine ⟨(finOrderIsoWreathElemOne n).symm z, ?_,
      (finOrderIsoWreathElemOne n).apply_symm_apply z⟩
    rw [← pin_permMulEquivOne_eq_peakValSet σ]
    rwa [← finOrderIsoWreathElemOne_apply, (finOrderIsoWreathElemOne n).apply_symm_apply]

/-- Explicit bijection `apsTypeFinset n d ≃ apsFinset 1 n d` via `finOrderIsoWreathElemOne n`. -/
noncomputable def apsTypeFinsetEquivApsFinsetOne (n d : ℕ) :
    apsTypeFinset n d ≃ apsFinset 1 n d where
  toFun P :=
    ⟨P.1.map (finOrderIsoWreathElemOne n).toEquiv.toEmbedding, by
      rcases mem_apsTypeFinset_iff.mp P.2 with ⟨hcard, σ, hσ⟩
      refine mem_apsFinset_iff.mpr ⟨Nat.one_pos, by simpa using hcard,
        permMulEquivEquivariantWreathPermOne n σ, ?_⟩
      rw [← hσ, map_finOrderIsoWreathElemOne_pin]⟩
  invFun Q :=
    ⟨Q.1.map (finOrderIsoWreathElemOne n).symm.toEquiv.toEmbedding, by
      rcases mem_apsFinset_iff.mp Q.2 with ⟨_, hcard, w, hw⟩
      let σ := (permMulEquivEquivariantWreathPermOne n).symm w
      refine mem_apsTypeFinset_iff.mpr ⟨by simpa using hcard, σ, ?_⟩
      have hw' : EquivariantWreathPerm.pin Nat.one_pos
          (permMulEquivEquivariantWreathPermOne n σ) = Q.1 := by simpa [σ] using hw
      rw [← hw', ← map_finOrderIsoWreathElemOne_pin σ]
      ext y; simp⟩
  left_inv P := by ext y; simp
  right_inv Q := by
    apply Subtype.ext; dsimp only; rw [Finset.map_map]; ext z; rw [Finset.mem_map]
    have hemb : ∀ w : WreathElem 1 n,
        ((finOrderIsoWreathElemOne n).symm.toEquiv.toEmbedding.trans
          (finOrderIsoWreathElemOne n).toEquiv.toEmbedding) w = w := fun w ↦ by
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      exact (finOrderIsoWreathElemOne n).apply_symm_apply w
    exact ⟨fun ⟨w, hw, heq⟩ ↦ by rwa [← heq, hemb w], fun hz ↦ ⟨z, hz, hemb z⟩⟩

/-- Cardinality equality `#APS_d(1, n) = #APS_d(S_n)`. -/
theorem card_apsFinset_one (n d : ℕ) : (apsFinset 1 n d).card = (apsTypeFinset n d).card := by
  rw [← Fintype.card_coe (apsFinset 1 n d), ← Fintype.card_coe (apsTypeFinset n d)]
  exact Fintype.card_congr (apsTypeFinsetEquivApsFinsetOne n d).symm

/-- Cardinality of the complement subtype `{x : Fin n // x ∉ S}` when `S.card = k`. -/
theorem card_subtype_not_mem (n : ℕ) (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k) :
    Fintype.card {x : Fin n // x ∉ S} = n - k := by
  have hcompl : Fintype.card {x : Fin n // x ∉ S} = Fintype.card ↥(Sᶜ) :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ (Finset.mem_compl).symm)
  rw [hcompl, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hk]

/-- Order isomorphism `{x : Fin n // x ∉ S} ≃o Fin (n - k)` when `S.card = k`. -/
noncomputable def subFinOrderIso (n : ℕ) (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k) :
    {x : Fin n // x ∉ S} ≃o Fin (n - k) :=
  (Fintype.orderIsoFinOfCardEq {x : Fin n // x ∉ S} (card_subtype_not_mem n S k hk)).symm

/-- Order-preserving standardization `{z : WreathElem m n // z.coordOf ∉ S} ≃o WreathElem m (n - k)`
for `S : Finset (Fin n)` with `S.card = k`. -/
noncomputable def subAlphabetOrderIso (m n : ℕ) (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k) :
    {z : WreathElem m n // z.coordOf ∉ S} ≃o WreathElem m (n - k) where
  toFun z := WreathElem.mk z.1.expOf (subFinOrderIso n S k hk ⟨z.1.coordOf, z.2⟩)
  invFun y :=
    ⟨WreathElem.mk y.expOf ((subFinOrderIso n S k hk).symm y.coordOf).1, by
      have hm : 0 < m := y.expOf.pos
      rw [WreathElem.coordOf_mk hm]
      exact ((subFinOrderIso n S k hk).symm y.coordOf).2⟩
  left_inv z := by
    have hm : 0 < m := z.1.expOf.pos
    ext1
    simp only [WreathElem.expOf_mk hm, WreathElem.coordOf_mk hm, OrderIso.symm_apply_apply]
    exact WreathElem.mk_expOf_coordOf hm z.1
  right_inv y := by
    have hm : 0 < m := y.expOf.pos
    simp only [WreathElem.expOf_mk hm, WreathElem.coordOf_mk hm, Subtype.coe_eta,
      OrderIso.apply_symm_apply]
    exact WreathElem.mk_expOf_coordOf hm y
  map_rel_iff' {z₁ z₂} := by
    have hm : 0 < m := z₁.1.expOf.pos
    change WreathElem.mk z₁.1.expOf (subFinOrderIso n S k hk ⟨z₁.1.coordOf, z₁.2⟩) ≤
        WreathElem.mk z₂.1.expOf (subFinOrderIso n S k hk ⟨z₂.1.coordOf, z₂.2⟩) ↔ z₁ ≤ z₂
    rw [WreathElem.mk_le_mk_iff hm]
    change z₂.1.expOf < z₁.1.expOf ∨ (z₁.1.expOf = z₂.1.expOf ∧
        subFinOrderIso n S k hk ⟨z₂.1.coordOf, z₂.2⟩ ≤
          subFinOrderIso n S k hk ⟨z₁.1.coordOf, z₁.2⟩) ↔ z₁.1 ≤ z₂.1
    rw [(subFinOrderIso n S k hk).le_iff_le]
    change z₂.1.expOf < z₁.1.expOf ∨
        (z₁.1.expOf = z₂.1.expOf ∧ z₂.1.coordOf ≤ z₁.1.coordOf) ↔ z₁.1 ≤ z₂.1
    exact (WreathElem.le_iff z₁.1 z₂.1).symm

/-- Standardized element of `z : WreathElem m n` avoiding coordinates `S : Finset (Fin n)`. -/
noncomputable def standardizeElem (m n : ℕ) (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k)
    (z : WreathElem m n) (hz : z.coordOf ∉ S) : WreathElem m (n - k) :=
  subAlphabetOrderIso m n S k hk ⟨z, hz⟩

theorem standardizeElem_def (m n : ℕ) (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k)
    (z : WreathElem m n) (hz : z.coordOf ∉ S) :
    standardizeElem m n S k hk z hz = subAlphabetOrderIso m n S k hk ⟨z, hz⟩ := rfl

@[simp, grind =] theorem expOf_standardizeElem (m n : ℕ) (S : Finset (Fin n)) (k : ℕ)
    (hk : S.card = k) (z : WreathElem m n) (hz : z.coordOf ∉ S) :
    (standardizeElem m n S k hk z hz).expOf = z.expOf := by
  rw [standardizeElem_def]
  change (WreathElem.mk z.expOf (subFinOrderIso n S k hk ⟨z.coordOf, hz⟩)).expOf = z.expOf
  exact WreathElem.expOf_mk z.expOf.pos _ _

@[simp, grind =] theorem coordOf_standardizeElem (m n : ℕ) (S : Finset (Fin n)) (k : ℕ)
    (hk : S.card = k) (z : WreathElem m n) (hz : z.coordOf ∉ S) :
    (standardizeElem m n S k hk z hz).coordOf = subFinOrderIso n S k hk ⟨z.coordOf, hz⟩ := by
  rw [standardizeElem_def]
  change (WreathElem.mk z.expOf (subFinOrderIso n S k hk ⟨z.coordOf, hz⟩)).coordOf = _
  exact WreathElem.coordOf_mk z.expOf.pos _ _

/-- `standardizeElem` strictly preserves order `<`. -/
theorem standardizeElem_lt_iff {m n : ℕ} (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k)
    {z₁ z₂ : WreathElem m n} (hz₁ : z₁.coordOf ∉ S) (hz₂ : z₂.coordOf ∉ S) :
    standardizeElem m n S k hk z₁ hz₁ < standardizeElem m n S k hk z₂ hz₂ ↔ z₁ < z₂ :=
  (subAlphabetOrderIso m n S k hk).lt_iff_lt

/-- Standardization of `P : Finset (WreathElem m n)` removing elements with coordinates in `S`. -/
noncomputable def standardizeFinset (m n : ℕ) (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k)
    (P : Finset (WreathElem m n)) : Finset (WreathElem m (n - k)) :=
  (P.subtype fun z ↦ z.coordOf ∉ S).map (subAlphabetOrderIso m n S k hk).toEquiv.toEmbedding

theorem standardizeFinset_def (m n : ℕ) (S : Finset (Fin n)) (k : ℕ) (hk : S.card = k)
    (P : Finset (WreathElem m n)) :
    standardizeFinset m n S k hk P =
      (P.subtype fun z ↦ z.coordOf ∉ S).map
        (subAlphabetOrderIso m n S k hk).toEquiv.toEmbedding := rfl

@[simp, grind =] theorem mem_standardizeFinset_iff {m n : ℕ} {S : Finset (Fin n)} {k : ℕ}
    (hk : S.card = k) {P : Finset (WreathElem m n)} {y : WreathElem m (n - k)} :
    y ∈ standardizeFinset m n S k hk P ↔
      ∃ (z : WreathElem m n) (hz : z.coordOf ∉ S), z ∈ P ∧ standardizeElem m n S k hk z hz = y := by
  rw [standardizeFinset_def, Finset.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨z, hz⟩, hmem, rfl⟩; exact ⟨z, hz, Finset.mem_subtype.mp hmem, rfl⟩
  · rintro ⟨z, hz, hmem, rfl⟩; exact ⟨⟨z, hz⟩, Finset.mem_subtype.mpr hmem, rfl⟩

/-- Norm projection characterization of `standardizeFinset`. -/
theorem mem_wNormSet_standardizeFinset_iff {m n : ℕ} {S : Finset (Fin n)} {k : ℕ}
    (hk : S.card = k) {P : Finset (WreathElem m n)} {y : Fin (n - k)} :
    y ∈ wNormSet (standardizeFinset m n S k hk P) ↔
      ∃ (z : WreathElem m n) (hz : z.coordOf ∉ S),
        z ∈ P ∧ subFinOrderIso n S k hk ⟨z.coordOf, hz⟩ = y := by
  rw [mem_wNormSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    rcases (mem_standardizeFinset_iff hk).mp hw with ⟨z, hz, hzP, rfl⟩
    exact ⟨z, hz, hzP, (coordOf_standardizeElem m n S k hk z hz).symm⟩
  · rintro ⟨z, hz, hzP, rfl⟩
    exact ⟨standardizeElem m n S k hk z hz,
      (mem_standardizeFinset_iff hk).mpr ⟨z, hz, hzP, rfl⟩,
      coordOf_standardizeElem m n S k hk z hz⟩

/-- When `wNormSet P` is disjoint from `S`, standardization preserves cardinality. -/
theorem card_standardizeFinset_of_disjoint {m n : ℕ} {S : Finset (Fin n)} {k : ℕ} (hk : S.card = k)
    {P : Finset (WreathElem m n)} (hdisj : Disjoint (wNormSet P) S) :
    (standardizeFinset m n S k hk P).card = P.card := by
  rw [standardizeFinset_def, Finset.card_map]
  let f : ↥P → {z : WreathElem m n // z.coordOf ∉ S} := fun z ↦
    ⟨z.1, Finset.disjoint_left.mp hdisj (mem_wNormSet_iff.mpr ⟨z.1, z.2, rfl⟩)⟩
  have hf_inj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Subtype.ext (congrArg (fun x : {z : WreathElem m n // z.coordOf ∉ S} ↦ x.1) h)
  have hsub : P.subtype (fun z ↦ z.coordOf ∉ S) = P.attach.map ⟨f, hf_inj⟩ := by
    ext ⟨z, hz⟩
    rw [Finset.mem_subtype, Finset.mem_map]
    exact ⟨fun h ↦ ⟨⟨z, h⟩, Finset.mem_attach _ _, rfl⟩,
      fun ⟨⟨a, ha⟩, _, heq⟩ ↦ by cases heq; exact ha⟩
  rw [hsub, Finset.card_map, Finset.card_attach]

/-- Standardization commutes with taking root-exponent slices `piSlice i`. -/
@[simp, grind =] theorem piSlice_standardizeFinset {m n : ℕ} (S : Finset (Fin n)) (k : ℕ)
    (hk : S.card = k) (i : Fin m) (P : Finset (WreathElem m n)) :
    piSlice i (standardizeFinset m n S k hk P) = standardizeFinset m n S k hk (piSlice i P) := by
  ext y
  rw [mem_piSlice_iff, mem_standardizeFinset_iff hk, mem_standardizeFinset_iff hk]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨z, hz, hzP, rfl⟩, hexp⟩
    rw [expOf_standardizeElem] at hexp
    exact ⟨z, hz, mem_piSlice_iff.mpr ⟨hzP, hexp⟩, rfl⟩
  · rintro ⟨z, hz, hzi, rfl⟩
    rcases mem_piSlice_iff.mp hzi with ⟨hzP, hexp⟩
    exact ⟨⟨z, hz, hzP, rfl⟩, by rwa [expOf_standardizeElem]⟩

end PinnaclesAndAdmissibility

section Witnesses

/-- Non-vacuity witness: `{WreathElem.baseElem Nat.one_pos 0}` is an admissible pinnacle set
for $S_3 = G(1, 1, 3)$, realized by `Equiv.swap 1 2` under $3 \prec 2 \prec 1$. -/
theorem exists_mem_apsFinset_one_three :
    ({WreathElem.baseElem Nat.one_pos (0 : Fin 3)} : Finset (WreathElem 1 3)) ∈
      apsFinset 1 3 1 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) (2 : Fin 3)
  refine mem_apsFinset_iff.mpr ⟨Nat.one_pos, by simp,
    permMulEquivEquivariantWreathPermOne 3 σ, ?_⟩
  ext z
  rw [EquivariantWreathPerm.mem_pin_iff, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, rfl⟩
    have hi_rev := (isPeakAt_permMulEquivOne_iff σ i).mp hi
    rw [Equiv.Perm.isPeakAt_iff] at hi_rev
    rcases hi_rev with ⟨h1, h2, _, _⟩
    have hirev : i.rev = 1 := by
      fin_cases i
      · exact False.elim (by simp at h2)
      · rfl
      · exact False.elim (by simp at h1)
    rw [permMulEquivEquivariantWreathPermOne_apply_baseElem, hirev]
    have hσ1 : (σ 1).rev = 0 := by decide
    rw [hσ1]
  · rintro rfl
    refine ⟨(1 : Fin 3).rev, (isPeakAt_permMulEquivOne_iff σ (1 : Fin 3).rev).mpr ?_, ?_⟩
    · simp only [Fin.rev_rev, Equiv.Perm.isPeakAt_iff]
      exact ⟨by decide, by decide, by decide, by decide⟩
    · rw [permMulEquivEquivariantWreathPermOne_apply_baseElem, Fin.rev_rev]
      have hσ1 : (σ 1).rev = 0 := by decide
      rw [hσ1]

/-- Non-tautology witness: a norm-colliding subset `{WreathElem.mk 0 0, WreathElem.mk 1 0}` is
not an admissible pinnacle set for $G(2, 1, 2)$. -/
theorem norm_collision_not_mem_apsAllFinset :
    ({WreathElem.mk (0 : Fin 2) (0 : Fin 2), WreathElem.mk (1 : Fin 2) (0 : Fin 2)} :
      Finset (WreathElem 2 2)) ∉ apsAllFinset 2 2 := by
  intro h
  rcases mem_apsAllFinset_iff.mp h with ⟨hm, w, hw⟩
  have h0 : WreathElem.mk (0 : Fin 2) 0 ∈ EquivariantWreathPerm.pin hm w := by rw [hw]; simp
  have h1 : WreathElem.mk (1 : Fin 2) 0 ∈ EquivariantWreathPerm.pin hm w := by rw [hw]; simp
  rcases (EquivariantWreathPerm.mem_pin_iff hm w _).mp h0 with ⟨i₀, _, hi₀⟩
  rcases (EquivariantWreathPerm.mem_pin_iff hm w _).mp h1 with ⟨i₁, _, hi₁⟩
  have hcoord : i₀ = i₁ := (EquivariantWreathPerm.coordPermHom 2 2 w).injective <| by
    change (w.1 (WreathElem.baseElem (NeZero.pos 2) i₀)).coordOf =
      (w.1 (WreathElem.baseElem (NeZero.pos 2) i₁)).coordOf
    rw [hi₀, hi₁, WreathElem.coordOf_mk hm, WreathElem.coordOf_mk hm]
  subst hcoord
  have h01 : (0 : Fin 2) = 1 := (WreathElem.mk_eq_mk_iff.mp (hi₀.symm.trans hi₁)).1
  exact absurd h01 (by decide)

end Witnesses

end Papers.arxiv_2510_03580
