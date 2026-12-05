module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugh Dennin, "Derivatives of padded
   Schubert polynomials through pipe dreams", arXiv:2508.11879,
   https://arxiv.org/abs/2508.11879. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11879.PaddedSchubert

/-!
# The Partition $\Delta^\pi \PD(w)$, Bijection $\Phi_0$, and $(*, k)$-Alignment

Formalizes the domain partition $\Delta^\pi \PD(w) = \mathcal{P}_0 \sqcup \mathcal{P}_A \sqcup
\mathcal{P}_B$, the base bijection $\Phi_0 : \mathcal{P}_0 \to \bigcup_{w \lessdot_\pi t_{ab} w}
\PD(t_{ab} w)$ (`def:Phi_0`, `prop:Phi_0`), the $w$-only characterization of $\mathcal{P}_A$
(`prop:P_A only cares about w`), and $(*, k)$-aligned pairs together with `lem:aligned is slidable`
from Section 4 of Dennin (`arXiv:2508.11879`).

## Main declarations

- `deltaPDPairs`, `partZero`, `partA`, `partB`, `partZero_union_partA_union_partB`.
- `coversTarget`, `phiZero`, `phiZeroInv`, `phiZero_bijOn` (`prop:Phi_0`).
- `isDominatedPos_of_south_lt_west`, `mem_partA_iff_of_le` (`prop:P_A only cares about w`).
- `PairKind`, `IsAligned`, `isAligned_A_indep`, `isAligned_lt_pipe`, `isAligned_isSlidable`
  (`lem:aligned is slidable`).

## Source correspondence

Corresponds to `4_delta_bijection.tex` (§4.1 `def:Phi_0`,
`prop:P_A only cares about w`, §4.2 `lem:aligned is slidable`, and §4.3 `prop:Phi_0`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_11879

open Combinatorics.DoubleSchubert

private lemma perm_apply_inv_self₅ (w : SymmInf) (x : ℕ) :
    (w : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) x) = x := by simp

private lemma perm_inv_apply_self₅ (w : SymmInf) (x : ℕ) :
    ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) ((w : Equiv.Perm ℕ) x) = x := by simp

section PartitionAndPhiZero

/-- The set `Δ^π PD(w)` of pairs `(D, p)` with `D ∈ reducedPipeDreams n w` and `p` a
`π`-dominated bump of `D`. -/
noncomputable def deltaPDPairs (n : ℕ) (π w : SymmInf) : Finset (PipeDream n × (ℕ × ℕ)) :=
  (reducedPipeDreams n w).biUnion fun D ↦
    ((dominatedPositions D π).filter fun p ↦ ¬ isCross D p).image (D, ·)

theorem mem_deltaPDPairs_iff {n : ℕ} {π w : SymmInf} {x : PipeDream n × (ℕ × ℕ)} :
    x ∈ deltaPDPairs n π w ↔
      x.1 ∈ reducedPipeDreams n w ∧ x.2 ∈ dominatedPositions x.1 π ∧ ¬ isCross x.1 x.2 := by
  classical
  simp only [deltaPDPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨D, hD, p, ⟨hp, hnc⟩, rfl⟩
    exact ⟨hD, hp, hnc⟩
  · rintro ⟨hD, hp, hnc⟩
    exact ⟨x.1, hD, x.2, ⟨hp, hnc⟩, Prod.ext rfl rfl⟩

theorem mem_deltaPDPairs_iff_of_mem {n : ℕ} {π w : SymmInf} (hπn : π ∈ symmSubgroup n)
    {x : PipeDream n × (ℕ × ℕ)} :
    x ∈ deltaPDPairs n π w ↔
      x.1 ∈ reducedPipeDreams n w ∧ IsDominatedPos x.1 π x.2 ∧ ¬ isCross x.1 x.2 := by
  rw [mem_deltaPDPairs_iff, mem_dominatedPositions_iff_of_mem hπn]

/-- Part `𝒫₀`: pairs `(D, p) ∈ Δ^π PD(w)` with `(west_p, south_p) ∈ Inv(π w⁻¹)`. -/
noncomputable def partZero (n : ℕ) (π w : SymmInf) : Finset (PipeDream n × (ℕ × ℕ)) :=
  @Finset.filter _
    (fun x : PipeDream n × (ℕ × ℕ) ↦
      (westPipe x.1 x.2.1 x.2.2, southPipe x.1 x.2.1 x.2.2) ∈ inversionFinset (π * w⁻¹))
    (fun _ ↦ Classical.propDecidable _) (deltaPDPairs n π w)

/-- Part `𝒫_A`: pairs `(D, p) ∈ Δ^π PD(w)` with `south_p < west_p`. -/
noncomputable def partA (n : ℕ) (π w : SymmInf) : Finset (PipeDream n × (ℕ × ℕ)) :=
  (deltaPDPairs n π w).filter fun x ↦ southPipe x.1 x.2.1 x.2.2 < westPipe x.1 x.2.1 x.2.2

/-- Part `𝒫_B`: pairs `(D, p) ∈ Δ^π PD(w)` with `(west_p, south_p) ∈ coInv(π w⁻¹)`. -/
noncomputable def partB (n : ℕ) (π w : SymmInf) : Finset (PipeDream n × (ℕ × ℕ)) :=
  @Finset.filter _
    (fun x : PipeDream n × (ℕ × ℕ) ↦
      (westPipe x.1 x.2.1 x.2.2, southPipe x.1 x.2.1 x.2.2) ∈ coInversionSet (π * w⁻¹))
    (fun _ ↦ Classical.propDecidable _) (deltaPDPairs n π w)

theorem mem_partZero_iff {n : ℕ} {π w : SymmInf} {x : PipeDream n × (ℕ × ℕ)} :
    x ∈ partZero n π w ↔
      x ∈ deltaPDPairs n π w ∧
        (westPipe x.1 x.2.1 x.2.2, southPipe x.1 x.2.1 x.2.2) ∈ inversionFinset (π * w⁻¹) := by
  classical
  simp [partZero]

theorem mem_partA_iff {n : ℕ} {π w : SymmInf} {x : PipeDream n × (ℕ × ℕ)} :
    x ∈ partA n π w ↔
      x ∈ deltaPDPairs n π w ∧ southPipe x.1 x.2.1 x.2.2 < westPipe x.1 x.2.1 x.2.2 := by
  simp [partA]

theorem mem_partB_iff {n : ℕ} {π w : SymmInf} {x : PipeDream n × (ℕ × ℕ)} :
    x ∈ partB n π w ↔
      x ∈ deltaPDPairs n π w ∧
        (westPipe x.1 x.2.1 x.2.2, southPipe x.1 x.2.1 x.2.2) ∈ coInversionSet (π * w⁻¹) := by
  classical
  simp [partB]

theorem disjoint_partZero_partA (n : ℕ) (π w : SymmInf) :
    Disjoint (partZero n π w) (partA n π w) := by
  rw [Finset.disjoint_left]
  intro x h0 hA
  have h1 := mem_inversionFinset_iff.mp (mem_partZero_iff.mp h0).2
  have h2 := (mem_partA_iff.mp hA).2
  dsimp only at h1
  omega

theorem disjoint_partZero_partB (n : ℕ) (π w : SymmInf) :
    Disjoint (partZero n π w) (partB n π w) := by
  rw [Finset.disjoint_left]
  intro x h0 hB
  have h1 := mem_inversionFinset_iff.mp (mem_partZero_iff.mp h0).2
  have h2 := mem_coInversionSet_iff.mp (mem_partB_iff.mp hB).2
  dsimp only at h1 h2
  omega

theorem disjoint_partA_partB (n : ℕ) (π w : SymmInf) :
    Disjoint (partA n π w) (partB n π w) := by
  rw [Finset.disjoint_left]
  intro x hA hB
  have h1 := (mem_partA_iff.mp hA).2
  have h2 := mem_coInversionSet_iff.mp (mem_partB_iff.mp hB).2
  dsimp only at h2
  omega

theorem partZero_union_partA_union_partB (n : ℕ) (π w : SymmInf) :
    partZero n π w ∪ partA n π w ∪ partB n π w = deltaPDPairs n π w := by
  ext x
  simp only [Finset.mem_union, mem_partZero_iff, mem_partA_iff, mem_partB_iff]
  constructor
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  · intro hx
    rcases lt_or_gt_of_ne (westPipe_ne_southPipe x.1 x.2.1 x.2.2) with hab | hba
    · rcases mem_inversionFinset_or_coInversionSet (π * w⁻¹) hab with hinv | hco
      · exact Or.inl (Or.inl ⟨hx, hinv⟩)
      · exact Or.inr ⟨hx, hco⟩
    · exact Or.inl (Or.inr ⟨hx, hba⟩)

/-- Union of `reducedPipeDreams n v` over all `v` with `w ⋖_π v`. -/
noncomputable def coversTarget (n : ℕ) (π w : SymmInf) : Finset (PipeDream n) :=
  @Finset.filter _
    (fun Q : PipeDream n ↦ Q.IsReduced ∧ LeftBruhatCoverUnder π w Q.wirePerm)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

theorem mem_coversTarget_iff {n : ℕ} {π w : SymmInf} {Q : PipeDream n} :
    Q ∈ coversTarget n π w ↔ Q.IsReduced ∧ LeftBruhatCoverUnder π w Q.wirePerm := by
  classical
  simp [coversTarget]

theorem mem_coversTarget_iff_exists {n : ℕ} {π w : SymmInf} {Q : PipeDream n} :
    Q ∈ coversTarget n π w ↔
      ∃ v : SymmInf, LeftBruhatCoverUnder π w v ∧ Q ∈ reducedPipeDreams n v := by
  rw [mem_coversTarget_iff]
  constructor
  · rintro ⟨hred, hcov⟩
    exact ⟨Q.wirePerm, hcov, mem_reducedPipeDreams_iff.mpr ⟨hred, rfl⟩⟩
  · rintro ⟨v, hcov, hQ⟩
    rcases mem_reducedPipeDreams_iff.mp hQ with ⟨hred, rfl⟩
    exact ⟨hred, hcov⟩

/-- The base map `Φ₀` (`def:Phi_0`): replaces the bump at `x.2` with a crossing. -/
noncomputable def phiZero {n : ℕ} (x : PipeDream n × (ℕ × ℕ)) : PipeDream n :=
  insertCross x.1 x.2

theorem phiZero_def {n : ℕ} (x : PipeDream n × (ℕ × ℕ)) :
    phiZero x = insertCross x.1 x.2 := by rw [phiZero]

private lemma eraseCross_insertCross {n : ℕ} {D : PipeDream n} {p : ℕ × ℕ}
    (hb : ¬ isCross D p) (hu : p.1 + p.2 + 1 < n) :
    eraseCross (insertCross D p) p = D := by
  set p₀ : Fin n × Fin n := (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
  have hp_not : p₀ ∉ D.crossings := fun h ↦ hb ((isCross_iff D p).mpr ⟨p₀.1.isLt, p₀.2.isLt, h⟩)
  have hq : insertCross D p = toggleCross D p₀ hu := insertCross_eq_toggleCross D hb hu
  have hq_cross : (insertCross D p).crossings = insert p₀ D.crossings := by
    rw [hq, crossings_toggleCross, ite_eq_right hp_not]
  have hq_in : isCross (insertCross D p) p := (isCross_iff _ p).mpr
    ⟨p₀.1.isLt, p₀.2.isLt, by rw [hq_cross]; exact Finset.mem_insert_self _ _⟩
  have he : eraseCross (insertCross D p) p = toggleCross (insertCross D p) p₀ hu :=
    eraseCross_eq_toggleCross (insertCross D p) hq_in
  ext x
  have hp_in_q : p₀ ∈ (insertCross D p).crossings := by
    rw [hq_cross]; exact Finset.mem_insert_self _ _
  rw [he, crossings_toggleCross, ite_eq_left hp_in_q, hq_cross, Finset.erase_insert hp_not]

/-- `Φ₀` maps `𝒫₀` into `coversTarget n π w`, satisfying `Q.wirePerm = swapPerm a b * w` (`a < b`).
-/
theorem phiZero_mem_coversTarget {n : ℕ} {π w : SymmInf} (hπn : π ∈ symmSubgroup n)
    (hwπ : LeftWeakLE w π) {x : PipeDream n × (ℕ × ℕ)} (hx : x ∈ partZero n π w) :
    phiZero x ∈ coversTarget n π w ∧
      westPipe x.1 x.2.1 x.2.2 < southPipe x.1 x.2.1 x.2.2 ∧
      (phiZero x).wirePerm =
        swapPerm (westPipe x.1 x.2.1 x.2.2) (southPipe x.1 x.2.1 x.2.2) * w := by
  obtain ⟨hx_dp, hinv_π⟩ := mem_partZero_iff.mp hx
  obtain ⟨hx_pd, hdom, hbump⟩ := (mem_deltaPDPairs_iff_of_mem hπn).mp hx_dp
  rcases mem_reducedPipeDreams_iff.mp hx_pd with ⟨hred, hperm⟩
  set D := x.1
  set p := x.2
  set a := westPipe D p.1 p.2
  set b := southPipe D p.1 p.2
  have hu : p.1 + p.2 + 1 < n := isDominatedPos_lt_upper hπn hdom
  have hab : a < b := (mem_inversionFinset_iff.mp hinv_π).1
  have hco_w : (a, b) ∈ coInversionSet w⁻¹ :=
    inversionFinset_subset_iff_mul_inv_inversionFinset_subset_coInversionSet.mp
      (leftWeakLE_iff_inversionFinset_subset.mp hwπ) hinv_π
  have hinv_lt : ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a <
      ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b := by
    rw [hperm]; exact (mem_coInversionSet_iff.mp hco_w).2
  have hins := insertCross_spec hred hbump hu hab hinv_lt
  have hq_w : (phiZero x).wirePerm = swapPerm a b * w := by
    rw [phiZero_def, hins.2.1, hperm]
  have hcov : BruhatCover w (phiZero x).wirePerm := hperm ▸ hins.2.2.1
  have hle_π : LeftWeakLE (phiZero x).wirePerm π := by
    rw [hq_w]
    exact (leftWeakLE_swapPerm_mul_iff_mem_inversionFinset_mul_inv hwπ hab (hq_w ▸ hcov)).mpr
      hinv_π
  exact ⟨mem_coversTarget_iff.mpr ⟨hins.1, (leftBruhatCoverUnder_def _ _ _).mpr ⟨hcov, hle_π⟩⟩,
    hab, hq_w⟩

/-- Extracts the unique `(a, b)` with `a < b` from a `BruhatCover u v` witness. -/
noncomputable def bruhatCoverPair (u v : SymmInf) : ℕ × ℕ :=
  @dite _ (BruhatCover u v) (Classical.propDecidable _)
    (fun h ↦ let h' := (bruhatCover_def u v).mp h;
      (Classical.choose h', Classical.choose (Classical.choose_spec h')))
    (fun _ ↦ (0, 0))

/-- Specification of `bruhatCoverPair u v` when `BruhatCover u v` holds. -/
theorem bruhatCoverPair_spec {u v : SymmInf} (h : BruhatCover u v) :
    let ab := bruhatCoverPair u v
    ab.1 < ab.2 ∧ v = swapPerm ab.1 ab.2 * u ∧ coxeterLength v = coxeterLength u + 1 := by
  classical
  dsimp only [bruhatCoverPair]
  rw [dite_eq_left h]
  exact Classical.choose_spec (Classical.choose_spec ((bruhatCover_def u v).mp h))

/-- Inverse of `Φ₀` on `coversTarget n π w`. -/
noncomputable def phiZeroInv (w : SymmInf) {n : ℕ} (Q : PipeDream n) : PipeDream n × (ℕ × ℕ) :=
  let ab := bruhatCoverPair w Q.wirePerm
  let p := crossingPos Q ab.1 ab.2
  (eraseCross Q p, p)

private lemma phiZeroInv_spec {n : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hwπ : LeftWeakLE w π) {Q : PipeDream n} (hQ : Q ∈ coversTarget n π w) :
    let x := phiZeroInv w Q
    let ab := bruhatCoverPair w Q.wirePerm
    x.1 ∈ reducedPipeDreams n w ∧ IsDominatedPos x.1 π x.2 ∧ ¬ isCross x.1 x.2 ∧
      (westPipe x.1 x.2.1 x.2.2, southPipe x.1 x.2.1 x.2.2) ∈ inversionFinset (π * w⁻¹) ∧
      ab.1 < ab.2 ∧ Q.wirePerm = swapPerm ab.1 ab.2 * w ∧ phiZero x = Q := by
  intro x ab
  rcases mem_coversTarget_iff.mp hQ with ⟨hred, hcov_u⟩
  rcases (leftBruhatCoverUnder_def π w Q.wirePerm).mp hcov_u with ⟨hcov, hqle⟩
  obtain ⟨hab, hq_eq, hq_len⟩ := bruhatCoverPair_spec hcov
  set a := ab.1
  set b := ab.2
  have hw_lt : ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a < ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b :=
    ((bruhatCover_swapPerm_mul_iff hab w).mp (hq_eq ▸ hcov)).1
  have hq_inv : (a, b) ∈ inversionFinset Q.wirePerm⁻¹ := by
    rw [mem_inversionFinset_iff, hq_eq, mul_inv_rev, swapPerm_inv, Subgroup.coe_mul,
      Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply, coe_swapPerm,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact ⟨hab, hw_lt⟩
  have hspec := crossingPos_spec_of_lt hred hab hq_inv
  set q := crossingPos Q a b
  have hq_cross : isCross Q q :=
    (crossingPos_spec hred hab.ne (by rwa [min_eq_left hab.le, max_eq_right hab.le])).1
  have hlen_er : coxeterLength (swapPerm (westPipe Q q.1 q.2) (southPipe Q q.1 q.2) *
      Q.wirePerm) + 1 = coxeterLength Q.wirePerm := by
    rw [hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.1, swapPerm_comm, hq_len, hq_eq, ← mul_assoc,
      swapPerm_mul_self, one_mul]
  have her := eraseCross_spec hred hq_cross hlen_er
  have hD_w : (eraseCross Q q).wirePerm = w := by
    rw [her.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hq_eq, ← mul_assoc,
      swapPerm_mul_self, one_mul]
  have hq_dom_Q : IsDominatedPos Q π q := isDominatedPos_of_isCross hred hπ hqle hq_cross
  have hq_dom_D : IsDominatedPos (eraseCross Q q) π q := by
    rw [isDominatedPos_def] at hq_dom_Q ⊢
    have hq_inv_a : ((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (southPipe Q q.1 q.2) =
        ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b := by
      rw [hspec.2.2.2.2.2.1, hq_eq, mul_inv_rev, swapPerm_inv, Subgroup.coe_mul,
        Equiv.Perm.coe_mul, Function.comp_apply, coe_swapPerm, Equiv.swap_apply_left]
    rw [her.2.2.2.2.2.2.1, hD_w, hspec.2.2.2.2.2.2.1, ← hq_inv_a]
    exact hq_dom_Q
  have hinv_π : (westPipe (eraseCross Q q) q.1 q.2, southPipe (eraseCross Q q) q.1 q.2) ∈
      inversionFinset (π * w⁻¹) := by
    rw [her.2.2.2.2.2.1, her.2.2.2.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1]
    exact (leftWeakLE_swapPerm_mul_iff_mem_inversionFinset_mul_inv hwπ hab
      (hq_eq ▸ hcov)).mp (hq_eq ▸ hqle)
  exact ⟨mem_reducedPipeDreams_iff.mpr ⟨her.1, hD_w⟩, hq_dom_D, her.2.2.2.1, hinv_π,
    hab, hq_eq, her.2.2.2.2.2.2.2.2.2⟩

/-- Proposition (`prop:Phi_0`): `phiZero` is a bijection from `partZero n π w` onto
`coversTarget n π w`, with inverse `phiZeroInv w`. -/
theorem phiZero_bijOn {n : ℕ} {π w : SymmInf} (hπ : IsDominant π) (hπn : π ∈ symmSubgroup n)
    (hwπ : LeftWeakLE w π) :
    Set.BijOn phiZero (partZero n π w : Set (PipeDream n × (ℕ × ℕ)))
      (coversTarget n π w : Set (PipeDream n)) := by
  refine ⟨fun x hx ↦ (phiZero_mem_coversTarget hπn hwπ hx).1, fun x₁ hx₁ x₂ hx₂ heq ↦ ?_,
    fun Q hQ ↦ ?_⟩
  · have h1 := phiZero_mem_coversTarget hπn hwπ hx₁
    have h2 := phiZero_mem_coversTarget hπn hwπ hx₂
    obtain ⟨hx₁_dp, hinv₁⟩ := mem_partZero_iff.mp hx₁
    obtain ⟨hx₂_dp, hinv₂⟩ := mem_partZero_iff.mp hx₂
    obtain ⟨hx₁_pd, hdom₁, hbump₁⟩ := (mem_deltaPDPairs_iff_of_mem hπn).mp hx₁_dp
    obtain ⟨hx₂_pd, hdom₂, hbump₂⟩ := (mem_deltaPDPairs_iff_of_mem hπn).mp hx₂_dp
    rcases mem_reducedPipeDreams_iff.mp hx₁_pd with ⟨hred₁, hperm₁⟩
    rcases mem_reducedPipeDreams_iff.mp hx₂_pd with ⟨hred₂, hperm₂⟩
    have hu₁ := isDominatedPos_lt_upper hπn hdom₁
    have hu₂ := isDominatedPos_lt_upper hπn hdom₂
    have hco₁ : ((x₁.1.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (westPipe x₁.1 x₁.2.1 x₁.2.2) <
        ((x₁.1.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (southPipe x₁.1 x₁.2.1 x₁.2.2) := by
      rw [hperm₁]
      exact (mem_coInversionSet_iff.mp
        (inversionFinset_subset_iff_mul_inv_inversionFinset_subset_coInversionSet.mp
          (leftWeakLE_iff_inversionFinset_subset.mp hwπ) hinv₁)).2
    have hco₂ : ((x₂.1.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (westPipe x₂.1 x₂.2.1 x₂.2.2) <
        ((x₂.1.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (southPipe x₂.1 x₂.2.1 x₂.2.2) := by
      rw [hperm₂]
      exact (mem_coInversionSet_iff.mp
        (inversionFinset_subset_iff_mul_inv_inversionFinset_subset_coInversionSet.mp
          (leftWeakLE_iff_inversionFinset_subset.mp hwπ) hinv₂)).2
    have hins₁ := insertCross_spec hred₁ hbump₁ hu₁ h1.2.1 hco₁
    have hins₂ := insertCross_spec hred₂ hbump₂ hu₂ h2.2.1 hco₂
    have hswap_eq : swapPerm (westPipe x₁.1 x₁.2.1 x₁.2.2) (southPipe x₁.1 x₁.2.1 x₁.2.2) =
        swapPerm (westPipe x₂.1 x₂.2.1 x₂.2.2) (southPipe x₂.1 x₂.2.1 x₂.2.2) := by
      have hmul : swapPerm (westPipe x₁.1 x₁.2.1 x₁.2.2) (southPipe x₁.1 x₁.2.1 x₁.2.2) * w =
          swapPerm (westPipe x₂.1 x₂.2.1 x₂.2.2) (southPipe x₂.1 x₂.2.1 x₂.2.2) * w := by
        rw [← h1.2.2, ← h2.2.2, heq]
      exact mul_right_cancel hmul
    obtain ⟨ha_eq, hb_eq⟩ := eq_of_swapPerm_eq_of_lt h1.2.1 h2.2.1 hswap_eq
    have hpos_eq : x₁.2 = x₂.2 := by
      have hq₁ : x₁.2 = crossingPos (phiZero x₁) (westPipe x₁.1 x₁.2.1 x₁.2.2)
          (southPipe x₁.1 x₁.2.1 x₁.2.2) := by
        refine eq_crossingPos_of_isReduced hins₁.1 hins₁.2.2.2.2.1 ?_
        rw [hins₁.2.2.2.2.2.1, hins₁.2.2.2.2.2.2, Sym2.eq_swap]
      have hq₂ : x₂.2 = crossingPos (phiZero x₂) (westPipe x₂.1 x₂.2.1 x₂.2.2)
          (southPipe x₂.1 x₂.2.1 x₂.2.2) := by
        refine eq_crossingPos_of_isReduced hins₂.1 hins₂.2.2.2.2.1 ?_
        rw [hins₂.2.2.2.2.2.1, hins₂.2.2.2.2.2.2, Sym2.eq_swap]
      rw [hq₁, hq₂, heq, ha_eq, hb_eq]
    have hD_eq : x₁.1 = x₂.1 := by
      rw [← eraseCross_insertCross hbump₁ hu₁, ← eraseCross_insertCross hbump₂ hu₂,
        ← phiZero_def x₁, ← phiZero_def x₂, heq, hpos_eq]
    exact Prod.ext hD_eq hpos_eq
  · have hs := phiZeroInv_spec hπ hwπ hQ
    refine ⟨phiZeroInv w Q, mem_partZero_iff.mpr
      ⟨(mem_deltaPDPairs_iff_of_mem hπn).mpr ⟨hs.1, hs.2.1, hs.2.2.1⟩, hs.2.2.2.1⟩, hs.2.2.2.2.2.2⟩

theorem phiZeroInv_mem_partZero {n : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) {Q : PipeDream n}
    (hQ : Q ∈ coversTarget n π w) :
    phiZeroInv w Q ∈ partZero n π w ∧ phiZero (phiZeroInv w Q) = Q := by
  have hs := phiZeroInv_spec hπ hwπ hQ
  exact ⟨mem_partZero_iff.mpr ⟨(mem_deltaPDPairs_iff_of_mem hπn).mpr ⟨hs.1, hs.2.1, hs.2.2.1⟩,
    hs.2.2.2.1⟩, hs.2.2.2.2.2.2⟩

theorem phiZeroInv_phiZero {n : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) {x : PipeDream n × (ℕ × ℕ)}
    (hx : x ∈ partZero n π w) :
    phiZeroInv w (phiZero x) = x := by
  have hbij := phiZero_bijOn hπ hπn hwπ
  have hQ : phiZero x ∈ coversTarget n π w := (phiZero_mem_coversTarget hπn hwπ hx).1
  obtain ⟨hinv_mem, hinv_eq⟩ := phiZeroInv_mem_partZero hπ hπn hwπ hQ
  exact hbij.injOn hinv_mem hx hinv_eq

theorem card_partZero_eq_card_coversTarget {n : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) :
    (partZero n π w).card = (coversTarget n π w).card :=
  Finset.card_bij (fun x _ ↦ phiZero x)
    (fun _ hx ↦ (phiZero_mem_coversTarget hπn hwπ hx).1)
    (phiZero_bijOn hπ hπn hwπ).injOn
    (fun _ hQ ↦ let h := (phiZero_bijOn hπ hπn hwπ).surjOn hQ;
      ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩)

end PartitionAndPhiZero

section POnlyCaresAndAlignment

/-- Proposition (`prop:P_A only cares about w`): if `D.IsReduced`, `p` is a bump of `D` with
`southPipe D p.1 p.2 < westPipe D p.1 p.2`, `π` is dominant, and `D.wirePerm ≤_L π`, then `p` is
automatically `π`-dominated in `D`. -/
theorem isDominatedPos_of_south_lt_west {n : ℕ} {D : PipeDream n} (hred : D.IsReduced)
    {π : SymmInf} (hπ : IsDominant π) (hwπ : LeftWeakLE D.wirePerm π) {p : ℕ × ℕ}
    (hbump : ¬ isCross D p) (hlt : southPipe D p.1 p.2 < westPipe D p.1 p.2) :
    IsDominatedPos D π p := by
  set s := southPipe D p.1 p.2
  set a := westPipe D p.1 p.2
  have hbp := enterCol_lt_of_bump hbump
  have hinv_sa : (s, a) ∈ inversionFinset D.wirePerm⁻¹ := by
    by_contra hnot
    have ⟨_, hent⟩ := enterCol_lt_of_not_inv_of_isReduced hred hlt hnot
    have h1 := hent p.1 hbp.2.1.le
    have h2 : enterCol D a p.1 < enterCol D s p.1 := hbp.2.2.2.2
    omega
  have hco_πw : (s, a) ∈ coInversionSet (π * D.wirePerm⁻¹) :=
    inversionFinset_subset_iff_inv_inversionFinset_subset_coInversionSet.mp
      (leftWeakLE_iff_inversionFinset_subset.mp hwπ) hinv_sa
  have hinv_π : (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a,
      ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) s) ∈ inversionFinset π := by
    rw [mem_inversionFinset_iff]
    exact ⟨(mem_inversionFinset_iff.mp hinv_sa).2, (mem_coInversionSet_iff.mp hco_πw).2⟩
  have hlt_code := ((lt_lehmerCode_inv_tfae (w := D.wirePerm) hπ
    (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a) s).out 4 1).mp (by simpa using hinv_π)
  rw [isDominatedPos_def]
  exact lt_of_le_of_lt hbp.1 hlt_code

/-- Membership in `partA n π w` depends only on `w` (provided `π` is dominant, `π ∈ symmSubgroup n`,
and `w ≤_L π`). -/
theorem mem_partA_iff_of_le {n : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) {x : PipeDream n × (ℕ × ℕ)} :
    x ∈ partA n π w ↔
      x.1 ∈ reducedPipeDreams n w ∧ ¬ isCross x.1 x.2 ∧
        southPipe x.1 x.2.1 x.2.2 < westPipe x.1 x.2.1 x.2.2 := by
  rw [mem_partA_iff, mem_deltaPDPairs_iff_of_mem hπn]
  constructor
  · rintro ⟨⟨h1, _, h3⟩, h4⟩; exact ⟨h1, h3, h4⟩
  · rintro ⟨h1, h2, h3⟩
    rcases mem_reducedPipeDreams_iff.mp h1 with ⟨hred, hperm⟩
    exact ⟨⟨h1, isDominatedPos_of_south_lt_west hred hπ (hperm ▸ hwπ) h2 h3, h2⟩, h3⟩

/-- Wildcard `* ∈ {A, B}` from Section 4 of Dennin (`arXiv:2508.11879`). -/
inductive PairKind
  | A
  | B
  deriving DecidableEq

/-- `(*, k)`-alignment predicate (`4_delta_bijection.tex:223-244`) on pairs `(D, p)`. -/
def IsAligned {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ) (D : PipeDream n)
    (p : ℕ × ℕ) : Prop :=
  ¬ isCross D p ∧ IsNorthwestOfPipe D k p ∧
    match kind with
    | .A => (westPipe D p.1 p.2, k) ∈ inversionFinset D.wirePerm⁻¹
    | .B => (westPipe D p.1 p.2, k) ∈ coInversionSet (π * D.wirePerm⁻¹) ∧
        p.1 < lehmerCode π⁻¹ ((π : Equiv.Perm ℕ) (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k))

theorem isAligned_def {n : ℕ} (π : SymmInf) (kind : PairKind) (k : ℕ) (D : PipeDream n)
    (p : ℕ × ℕ) :
    IsAligned π kind k D p ↔
      ¬ isCross D p ∧ IsNorthwestOfPipe D k p ∧
        match kind with
        | .A => (westPipe D p.1 p.2, k) ∈ inversionFinset D.wirePerm⁻¹
        | .B => (westPipe D p.1 p.2, k) ∈ coInversionSet (π * D.wirePerm⁻¹) ∧
            p.1 < lehmerCode π⁻¹
              ((π : Equiv.Perm ℕ) (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k)) :=
  Iff.rfl

/-- Remark (`4_delta_bijection.tex:442`): `(A, k)`-alignment is independent of `π`. -/
theorem isAligned_A_indep (π₁ π₂ : SymmInf) {n k : ℕ} (D : PipeDream n) (p : ℕ × ℕ) :
    IsAligned π₁ .A k D p ↔ IsAligned π₂ .A k D p := by
  simp only [IsAligned]

theorem isAligned_lt_pipe {π : SymmInf} {kind : PairKind} {n k : ℕ} {D : PipeDream n}
    {p : ℕ × ℕ} (hal : IsAligned π kind k D p) :
    westPipe D p.1 p.2 < k := by
  rcases hal with ⟨_, _, hcond⟩
  cases kind with
  | A => exact (mem_inversionFinset_iff.mp hcond).1
  | B => exact (mem_coInversionSet_iff.mp hcond.1).1

/-- Lemma (`lem:aligned is slidable`): every `(*, k)`-aligned pair `(D, p)` is slidable. -/
theorem isAligned_isSlidable {π : SymmInf} (hπ : IsDominant π) {kind : PairKind} {n k : ℕ}
    {D : PipeDream n} {p : ℕ × ℕ} (hal : IsAligned π kind k D p) :
    IsSlidable D p := by
  rcases hal with ⟨hbump, hnw, hcond⟩
  refine (isSlidable_def D p).mpr ⟨hbump, ?_⟩
  cases kind with
  | A =>
    have hinv := (mem_inversionFinset_iff.mp hcond).2
    exact lt_of_le_of_lt ((isNorthwestOfPipe_iff D k p).mp hnw).1 hinv
  | B =>
    have hco := (mem_coInversionSet_iff.mp hcond.1).2
    have hinv_π := ((lt_lehmerCode_inv_tfae (w := D.wirePerm) hπ p.1 k).out 1 4).mp hcond.2
    have hπ_gt : (π : Equiv.Perm ℕ) (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) <
        (π : Equiv.Perm ℕ) p.1 := (mem_inversionFinset_iff.mp hinv_π).2
    have hle_w : p.1 ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (westPipe D p.1 p.2) :=
      (enterCol_lt_of_bump hbump).1
    have hne_w : p.1 ≠ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (westPipe D p.1 p.2) := by
      intro heq
      dsimp only at hco
      rw [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply,
        ← heq] at hco
      omega
    exact lt_of_le_of_ne hle_w hne_w

end POnlyCaresAndAlignment

end Papers.arxiv_2508_11879
