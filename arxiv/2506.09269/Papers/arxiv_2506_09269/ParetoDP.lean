module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Duc Bui, "Straight-line Orthogonal
   Drawing of Complete Ternary Tree Requires $O(n^{1.032})$ Area", arXiv:2506.09269,
   https://arxiv.org/abs/2506.09269. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09269.Sym12Reduction
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polynomial-Time Pareto-Optimal Grid-Size Computation (Covella et al. Lemma 5)

Formalizes the polynomial-time Pareto-frontier algorithm (`main.tex:230-238`; Covella–Frati–
Patrignani 2021, Lemma 5) and the explicit small-level Pareto frontiers (`main.tex:251-257`):

* `computeParetoPairs`, `computeParetoSteps`: computable dynamic-programming algorithm with
  explicit operation counter maintaining the sorted Pareto frontier at each level `l`.
* `mem_computeParetoPairs_iff`: exactness `(w, h) ∈ computeParetoPairs l ↔ IsParetoOptimal l w h`.
* `computeParetoSteps_le` and `computeParetoSteps_isBigO`: explicit cubic bound
  `computeParetoSteps l ≤ 16 * (numNodes l) ^ 3` (polynomial in the number of nodes of `T_l`).
* `isParetoOptimal_one_iff`, `isParetoOptimal_two_iff`, `isParetoOptimal_three_iff`: exact
  Pareto-optimal pairs `(1, 1)`, `(3, 2)`, and `{(5, 5), (7, 4)}` for `l = 1, 2, 3`.
-/

public section

namespace Papers.arxiv_2506_09269

/-- Discrete Construction 1 size formula on natural-number pairs `(w, h)` with odd `w`. -/
@[expose] def c1Nat (pl pb : ℕ × ℕ) : ℕ × ℕ :=
  (2 * pl.2 + pb.1, (pl.1 + 1) / 2 + max (pl.1 / 2) pb.2)

/-- Discrete Construction 2 size formula on natural-number pairs `(w, h)` with odd `w`. -/
@[expose] def c2Nat (pl pb : ℕ × ℕ) : ℕ × ℕ :=
  (max (2 * pl.2 + 1) pb.1, pl.1 + pb.2)

/-- Agreement of `c1Nat` with `Sym12Plan.c1`. -/
theorem c1Nat_sym12 {l : ℕ} (pl pb : Sym12Plan (l + 1)) :
    c1Nat (pl.width, pl.height) (pb.width, pb.height) =
      ((Sym12Plan.c1 pl pb).width, (Sym12Plan.c1 pl pb).height) := by
  ext <;> simp only [c1Nat, Sym12Plan.width_eq_two_mul_halfWidth_add_one,
    Sym12Plan.halfWidth_c1, Sym12Plan.height_c1] <;> omega

/-- Agreement of `c2Nat` with `Sym12Plan.c2`. -/
theorem c2Nat_sym12 {l : ℕ} (pl pb : Sym12Plan (l + 1)) :
    c2Nat (pl.width, pl.height) (pb.width, pb.height) =
      ((Sym12Plan.c2 pl pb).width, (Sym12Plan.c2 pl pb).height) := by
  ext <;> simp only [c2Nat, Sym12Plan.width_eq_two_mul_halfWidth_add_one,
    Sym12Plan.halfWidth_c2, Sym12Plan.height_c2]; omega

/-- Upper bound `p.width ≤ 3 ^ l` and `p.height ≤ 3 ^ l` for every `p : Sym12Plan (l + 1)`. -/
theorem Sym12Plan.size_le_pow : {l : ℕ} → (p : Sym12Plan (l + 1)) →
    p.width ≤ 3 ^ l ∧ p.height ≤ 3 ^ l
  | 0, .base => by simp
  | l + 1, .c1 pl pb => by
    obtain ⟨hwl, hhl⟩ := Sym12Plan.size_le_pow pl
    obtain ⟨hwb, hhb⟩ := Sym12Plan.size_le_pow pb
    simp only [Sym12Plan.width_eq_two_mul_halfWidth_add_one, Sym12Plan.halfWidth_c1,
      Sym12Plan.height_c1, pow_succ] at *
    omega
  | l + 1, .c2 pl pb => by
    obtain ⟨hwl, hhl⟩ := Sym12Plan.size_le_pow pl
    obtain ⟨hwb, hhb⟩ := Sym12Plan.size_le_pow pb
    have hpow : 1 ≤ 3 ^ l := Nat.one_le_pow l 3 (by decide)
    simp only [Sym12Plan.width_eq_two_mul_halfWidth_add_one, Sym12Plan.halfWidth_c2,
      Sym12Plan.height_c2, pow_succ] at *
    omega

/-- Drop leading pairs dominated in height by `h` from a Pareto-ordered list, counting steps. -/
@[expose] def dropDominatedTimed (h : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) × ℕ
  | [] => ([], 1)
  | q :: rest =>
    if h ≤ q.2 then
      let r := dropDominatedTimed h rest
      (r.1, r.2 + 1)
    else
      (q :: rest, 1)

/-- Insert a candidate pair `p` into a Pareto-ordered list (strictly increasing width, strictly
decreasing height), counting list-inspection steps. -/
@[expose] def insertParetoTimed (p : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) × ℕ
  | [] => ([p], 1)
  | q :: rest =>
    if q.1 ≤ p.1 ∧ q.2 ≤ p.2 then
      (q :: rest, 1)
    else if p.1 < q.1 then
      let r := dropDominatedTimed p.2 (q :: rest)
      (p :: r.1, r.2 + 1)
    else if p.1 = q.1 then
      let r := dropDominatedTimed p.2 rest
      (p :: r.1, r.2 + 1)
    else
      let r := insertParetoTimed p rest
      (q :: r.1, r.2 + 1)

/-- Inner loop inserting all Construction 1 and 2 combinations for a fixed `pl` against `bs`. -/
@[expose] def paretoInnerTimed (pl : ℕ × ℕ) :
    List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) × ℕ
  | [], acc, steps => (acc, steps + 1)
  | pb :: rest, acc, steps =>
    let r1 := insertParetoTimed (c1Nat pl pb) acc
    let r2 := insertParetoTimed (c2Nat pl pb) r1.1
    paretoInnerTimed pl rest r2.1 (steps + r1.2 + r2.2 + 1)

/-- Outer loop computing the next level's Pareto frontier from the previous level `prev`. -/
@[expose] def paretoOuterTimed (allPrev : List (ℕ × ℕ)) :
    List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) × ℕ
  | [], acc, steps => (acc, steps + 1)
  | pl :: rest, acc, steps =>
    let r := paretoInnerTimed pl allPrev acc steps
    paretoOuterTimed allPrev rest r.1 r.2

/-- One dynamic-programming step from level `l` to level `l + 1`, with step count. -/
@[expose] def paretoStepTimed (prev : List (ℕ × ℕ)) : List (ℕ × ℕ) × ℕ :=
  paretoOuterTimed prev prev [] 0

/-- Computable dynamic-programming algorithm computing all Pareto-optimal pairs `(w, h)` at
level `l` together with its operation count (`main.tex:230-238`). -/
@[expose] def computeParetoPairsTimed : ℕ → List (ℕ × ℕ) × ℕ
  | 0 => ([], 0)
  | 1 => ([(1, 1)], 1)
  | l + 2 =>
    let rPrev := computeParetoPairsTimed (l + 1)
    let rStep := paretoStepTimed rPrev.1
    (rStep.1, rPrev.2 + rStep.2 + 1)

/-- The list of Pareto-optimal grid sizes computed at level `l`. -/
@[expose] def computeParetoPairs (l : ℕ) : List (ℕ × ℕ) :=
  (computeParetoPairsTimed l).1

/-- Total operation count of `computeParetoPairsTimed l`. -/
@[expose] def computeParetoSteps (l : ℕ) : ℕ :=
  (computeParetoPairsTimed l).2

/-- A list of pairs is strictly increasing in width and strictly decreasing in height. -/
private def IsParetoList (xs : List (ℕ × ℕ)) : Prop :=
  xs.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2)

private theorem isParetoList_length_le_aux : ∀ (xs : List (ℕ × ℕ)) (lo B : ℕ),
    IsParetoList xs → (∀ p ∈ xs, lo ≤ p.1 ∧ p.1 ≤ B) → xs.length ≤ B + 1 - lo
  | [], _, _, _, _ => Nat.zero_le _
  | a :: rest, lo, B, hP, hB => by
    rw [IsParetoList, List.pairwise_cons] at hP
    have ha := hB a (by simp)
    have hrest : ∀ p ∈ rest, a.1 + 1 ≤ p.1 ∧ p.1 ≤ B := fun p hp =>
      ⟨(hP.1 p hp).1, (hB p (List.mem_cons_of_mem a hp)).2⟩
    have ih := isParetoList_length_le_aux rest (a.1 + 1) B hP.2 hrest
    simp only [List.length_cons]
    omega

private theorem isParetoList_length_le {xs : List (ℕ × ℕ)} {B : ℕ}
    (hP : IsParetoList xs) (hB : ∀ p ∈ xs, 1 ≤ p.1 ∧ p.1 ≤ B) :
    xs.length ≤ B := by
  have h := isParetoList_length_le_aux xs 1 B hP hB
  omega

private theorem isParetoList_nodup {xs : List (ℕ × ℕ)} (hP : IsParetoList xs) : xs.Nodup :=
  hP.imp (fun h heq => by rw [heq] at h; exact lt_irrefl _ h.1)

private theorem dropDominatedTimed_spec (h : ℕ) : ∀ (xs : List (ℕ × ℕ)),
    IsParetoList xs →
    IsParetoList (dropDominatedTimed h xs).1 ∧
    (∀ q ∈ (dropDominatedTimed h xs).1, q ∈ xs ∧ q.2 < h) ∧
    (∀ q ∈ xs, q ∈ (dropDominatedTimed h xs).1 ∨ h ≤ q.2) ∧
    (dropDominatedTimed h xs).2 ≤ xs.length + 1
  | [], _ => by
    refine ⟨List.Pairwise.nil, by simp [dropDominatedTimed], by simp [dropDominatedTimed], by
      simp [dropDominatedTimed]⟩
  | q :: rest, hP => by
    rw [IsParetoList, List.pairwise_cons] at hP
    dsimp [dropDominatedTimed]
    split_ifs with hle
    · obtain ⟨hP', hsub, hcov, hst⟩ := dropDominatedTimed_spec h rest hP.2
      refine ⟨hP', fun r hr => ⟨List.mem_cons_of_mem q (hsub r hr).1, (hsub r hr).2⟩, ?_, by
        omega⟩
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr'
      · exact Or.inr hle
      · exact hcov r hr'
    · refine ⟨List.pairwise_cons.2 hP, ?_, fun r hr => Or.inl hr, by omega⟩
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr'
      · exact ⟨List.mem_cons_self, by omega⟩
      · have := hP.1 r hr'; exact ⟨List.mem_cons_of_mem q hr', by omega⟩

private theorem insertParetoTimed_spec (p : ℕ × ℕ) : ∀ (xs : List (ℕ × ℕ)),
    IsParetoList xs →
    IsParetoList (insertParetoTimed p xs).1 ∧
    (∀ q ∈ (insertParetoTimed p xs).1, q = p ∨ q ∈ xs) ∧
    (∀ w h : ℕ, (∃ q ∈ (insertParetoTimed p xs).1, q.1 ≤ w ∧ q.2 ≤ h) ↔
      (p.1 ≤ w ∧ p.2 ≤ h) ∨ (∃ q ∈ xs, q.1 ≤ w ∧ q.2 ≤ h)) ∧
    (insertParetoTimed p xs).2 ≤ xs.length + 2
  | [], _ => by
    refine ⟨List.pairwise_singleton _ _, fun q hq => Or.inl (List.mem_singleton.1 hq), ?_, by
      simp [insertParetoTimed]⟩
    intro w h; simp [insertParetoTimed]
  | q :: rest, hP => by
    rw [IsParetoList, List.pairwise_cons] at hP
    dsimp [insertParetoTimed]
    split_ifs with hdom hlt heq
    · refine ⟨List.pairwise_cons.2 hP, fun r hr => Or.inr hr, ?_, by omega⟩
      intro w h
      constructor
      · intro hr; exact Or.inr hr
      · rintro (⟨hpw, hph⟩ | hr)
        · exact ⟨q, List.mem_cons_self, hdom.1.trans hpw, hdom.2.trans hph⟩
        · exact hr
    · obtain ⟨hP', hsub, hcov, hst⟩ := dropDominatedTimed_spec p.2 (q :: rest)
        (List.pairwise_cons.2 hP)
      refine ⟨List.pairwise_cons.2 ⟨fun r hr => ?_, hP'⟩, ?_, ?_, by
        simp only [List.length_cons] at hst ⊢; omega⟩
      · rcases List.mem_cons.1 (hsub r hr).1 with rfl | hr'
        · exact ⟨hlt, (hsub r hr).2⟩
        · exact ⟨hlt.trans (hP.1 r hr').1, (hsub r hr).2⟩
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr'
        · exact Or.inl rfl
        · exact Or.inr (hsub r hr').1
      · intro w h
        constructor
        · rintro ⟨r, hr, hrw, hrh⟩
          rcases List.mem_cons.1 hr with rfl | hr'
          · exact Or.inl ⟨hrw, hrh⟩
          · exact Or.inr ⟨r, (hsub r hr').1, hrw, hrh⟩
        · rintro (⟨hpw, hph⟩ | ⟨r, hr, hrw, hrh⟩)
          · exact ⟨p, List.mem_cons_self, hpw, hph⟩
          · rcases hcov r hr with hmem | hdomp
            · exact ⟨r, List.mem_cons_of_mem p hmem, hrw, hrh⟩
            · have hr1 : p.1 ≤ r.1 := by
                rcases List.mem_cons.1 hr with rfl | hr'
                · omega
                · have := (hP.1 r hr').1; omega
              exact ⟨p, List.mem_cons_self, hr1.trans hrw, hdomp.trans hrh⟩
    · obtain ⟨hP', hsub, hcov, hst⟩ := dropDominatedTimed_spec p.2 rest hP.2
      refine ⟨List.pairwise_cons.2 ⟨fun r hr => ?_, hP'⟩, ?_, ?_, by omega⟩
      · exact ⟨heq ▸ (hP.1 r (hsub r hr).1).1, (hsub r hr).2⟩
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem q (hsub r hr').1)
      · intro w h
        constructor
        · rintro ⟨r, hr, hrw, hrh⟩
          rcases List.mem_cons.1 hr with rfl | hr'
          · exact Or.inl ⟨hrw, hrh⟩
          · exact Or.inr ⟨r, List.mem_cons_of_mem q (hsub r hr').1, hrw, hrh⟩
        · rintro (⟨hpw, hph⟩ | ⟨r, hr, hrw, hrh⟩)
          · exact ⟨p, List.mem_cons_self, hpw, hph⟩
          · rcases List.mem_cons.1 hr with rfl | hr'
            · exact ⟨p, List.mem_cons_self, heq ▸ hrw, by omega⟩
            · rcases hcov r hr' with hmem | hdomp
              · exact ⟨r, List.mem_cons_of_mem p hmem, hrw, hrh⟩
              · have := (hP.1 r hr').1
                exact ⟨p, List.mem_cons_self, by omega, hdomp.trans hrh⟩
    · have hqlt : q.1 < p.1 := by omega
      have hplt : p.2 < q.2 := by omega
      obtain ⟨hP', hsub, hcov, hst⟩ := insertParetoTimed_spec p rest hP.2
      refine ⟨List.pairwise_cons.2 ⟨fun r hr => ?_, hP'⟩, ?_, ?_, by omega⟩
      · rcases hsub r hr with rfl | hr'
        · exact ⟨hqlt, hplt⟩
        · exact hP.1 r hr'
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr'
        · exact Or.inr List.mem_cons_self
        · rcases hsub r hr' with rfl | hr''
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem q hr'')
      · intro w h
        constructor
        · rintro ⟨r, hr, hrw, hrh⟩
          rcases List.mem_cons.1 hr with rfl | hr'
          · exact Or.inr ⟨r, List.mem_cons_self, hrw, hrh⟩
          · rcases (hcov w h).1 ⟨r, hr', hrw, hrh⟩ with hp | ⟨s, hs, hsw, hsh⟩
            · exact Or.inl hp
            · exact Or.inr ⟨s, List.mem_cons_of_mem q hs, hsw, hsh⟩
        · rintro (hp | ⟨r, hr, hrw, hrh⟩)
          · obtain ⟨s, hs, hsw, hsh⟩ := (hcov w h).2 (Or.inl hp)
            exact ⟨s, List.mem_cons_of_mem q hs, hsw, hsh⟩
          · rcases List.mem_cons.1 hr with rfl | hr'
            · exact ⟨r, List.mem_cons_self, hrw, hrh⟩
            · obtain ⟨s, hs, hsw, hsh⟩ := (hcov w h).2 (Or.inr ⟨r, hr', hrw, hrh⟩)
              exact ⟨s, List.mem_cons_of_mem q hs, hsw, hsh⟩

private theorem paretoInnerTimed_spec (pl : ℕ × ℕ) (B : ℕ)
    (hpl : 1 ≤ pl.1 ∧ pl.1 ≤ B ∧ 1 ≤ pl.2 ∧ pl.2 ≤ B) :
    ∀ (bs acc : List (ℕ × ℕ)) (steps : ℕ),
      IsParetoList acc →
      (∀ q ∈ acc, 1 ≤ q.1 ∧ q.1 ≤ 3 * B) →
      (∀ pb ∈ bs, 1 ≤ pb.1 ∧ pb.1 ≤ B ∧ 1 ≤ pb.2 ∧ pb.2 ≤ B) →
      let r := paretoInnerTimed pl bs acc steps
      IsParetoList r.1 ∧
      (∀ q ∈ r.1, 1 ≤ q.1 ∧ q.1 ≤ 3 * B) ∧
      (∀ q ∈ r.1, q ∈ acc ∨ ∃ pb ∈ bs, q = c1Nat pl pb ∨ q = c2Nat pl pb) ∧
      (∀ w h : ℕ, (∃ q ∈ r.1, q.1 ≤ w ∧ q.2 ≤ h) ↔
        (∃ q ∈ acc, q.1 ≤ w ∧ q.2 ≤ h) ∨
        ∃ pb ∈ bs, ((c1Nat pl pb).1 ≤ w ∧ (c1Nat pl pb).2 ≤ h) ∨
                   ((c2Nat pl pb).1 ≤ w ∧ (c2Nat pl pb).2 ≤ h)) ∧
      r.2 ≤ steps + 1 + bs.length * (6 * B + 5)
  | [], acc, steps, hP, hacc, _ => by
    refine ⟨hP, hacc, fun q hq => Or.inl hq, ?_, by simp [paretoInnerTimed]⟩
    intro w h; simp [paretoInnerTimed]
  | pb :: rest, acc, steps, hP, hacc, hbs => by
    have hpb := hbs pb List.mem_cons_self
    have hc1_bd : 1 ≤ (c1Nat pl pb).1 ∧ (c1Nat pl pb).1 ≤ 3 * B := by
      dsimp [c1Nat]; omega
    have hc2_bd : 1 ≤ (c2Nat pl pb).1 ∧ (c2Nat pl pb).1 ≤ 3 * B := by
      dsimp [c2Nat]; omega
    have hacc_len : acc.length ≤ 3 * B := isParetoList_length_le hP hacc
    obtain ⟨hP1, hsub1, hcov1, hst1⟩ := insertParetoTimed_spec (c1Nat pl pb) acc hP
    have hacc1 : ∀ q ∈ (insertParetoTimed (c1Nat pl pb) acc).1, 1 ≤ q.1 ∧ q.1 ≤ 3 * B := by
      intro q hq; rcases hsub1 q hq with rfl | hq'
      · exact hc1_bd
      · exact hacc q hq'
    have hlen1 : (insertParetoTimed (c1Nat pl pb) acc).1.length ≤ 3 * B :=
      isParetoList_length_le hP1 hacc1
    obtain ⟨hP2, hsub2, hcov2, hst2⟩ :=
      insertParetoTimed_spec (c2Nat pl pb) (insertParetoTimed (c1Nat pl pb) acc).1 hP1
    have hacc2 : ∀ q ∈ (insertParetoTimed (c2Nat pl pb)
        (insertParetoTimed (c1Nat pl pb) acc).1).1, 1 ≤ q.1 ∧ q.1 ≤ 3 * B := by
      intro q hq; rcases hsub2 q hq with rfl | hq'
      · exact hc2_bd
      · exact hacc1 q hq'
    obtain ⟨hPf, haccf, hsubf, hcovf, hstf⟩ := paretoInnerTimed_spec pl B hpl rest
      (insertParetoTimed (c2Nat pl pb) (insertParetoTimed (c1Nat pl pb) acc).1).1
      (steps + (insertParetoTimed (c1Nat pl pb) acc).2 +
        (insertParetoTimed (c2Nat pl pb) (insertParetoTimed (c1Nat pl pb) acc).1).2 + 1)
      hP2 hacc2 (fun q hq => hbs q (List.mem_cons_of_mem pb hq))
    refine ⟨hPf, haccf, ?_, ?_, ?_⟩
    · intro q hq
      rcases hsubf q hq with hq2 | ⟨pb', hpb', hEq⟩
      · rcases hsub2 q hq2 with rfl | hq1
        · exact Or.inr ⟨pb, List.mem_cons_self, Or.inr rfl⟩
        · rcases hsub1 q hq1 with rfl | hq0
          · exact Or.inr ⟨pb, List.mem_cons_self, Or.inl rfl⟩
          · exact Or.inl hq0
      · exact Or.inr ⟨pb', List.mem_cons_of_mem pb hpb', hEq⟩
    · intro w h
      dsimp only [paretoInnerTimed]
      rw [hcovf w h, hcov2 w h, hcov1 w h]
      constructor
      · rintro ((hc2 | (hc1 | hacc0)) | ⟨pb', hpb', hpb''⟩)
        · exact Or.inr ⟨pb, List.mem_cons_self, Or.inr hc2⟩
        · exact Or.inr ⟨pb, List.mem_cons_self, Or.inl hc1⟩
        · exact Or.inl hacc0
        · exact Or.inr ⟨pb', List.mem_cons_of_mem pb hpb', hpb''⟩
      · rintro (hacc0 | ⟨pb', hpb', hpb''⟩)
        · exact Or.inl (Or.inr (Or.inr hacc0))
        · rcases List.mem_cons.1 hpb' with rfl | hpb'r
          · rcases hpb'' with hc1 | hc2
            · exact Or.inl (Or.inr (Or.inl hc1))
            · exact Or.inl (Or.inl hc2)
          · exact Or.inr ⟨pb', hpb'r, hpb''⟩
    · dsimp [paretoInnerTimed]
      have h1 : (insertParetoTimed (c1Nat pl pb) acc).2 ≤ 3 * B + 2 := by omega
      have h2 : (insertParetoTimed (c2Nat pl pb) (insertParetoTimed (c1Nat pl pb) acc).1).2 ≤
          3 * B + 2 := by omega
      nlinarith

private theorem paretoOuterTimed_spec (allPrev : List (ℕ × ℕ)) (B : ℕ)
    (hall : ∀ pb ∈ allPrev, 1 ≤ pb.1 ∧ pb.1 ≤ B ∧ 1 ≤ pb.2 ∧ pb.2 ≤ B) :
    ∀ (pls acc : List (ℕ × ℕ)) (steps : ℕ),
      IsParetoList acc →
      (∀ q ∈ acc, 1 ≤ q.1 ∧ q.1 ≤ 3 * B) →
      (∀ pl ∈ pls, 1 ≤ pl.1 ∧ pl.1 ≤ B ∧ 1 ≤ pl.2 ∧ pl.2 ≤ B) →
      let r := paretoOuterTimed allPrev pls acc steps
      IsParetoList r.1 ∧
      (∀ q ∈ r.1, 1 ≤ q.1 ∧ q.1 ≤ 3 * B) ∧
      (∀ q ∈ r.1, q ∈ acc ∨ ∃ pl ∈ pls, ∃ pb ∈ allPrev, q = c1Nat pl pb ∨ q = c2Nat pl pb) ∧
      (∀ w h : ℕ, (∃ q ∈ r.1, q.1 ≤ w ∧ q.2 ≤ h) ↔
        (∃ q ∈ acc, q.1 ≤ w ∧ q.2 ≤ h) ∨
        ∃ pl ∈ pls, ∃ pb ∈ allPrev,
          ((c1Nat pl pb).1 ≤ w ∧ (c1Nat pl pb).2 ≤ h) ∨
          ((c2Nat pl pb).1 ≤ w ∧ (c2Nat pl pb).2 ≤ h)) ∧
      r.2 ≤ steps + 1 + pls.length * (1 + allPrev.length * (6 * B + 5))
  | [], acc, steps, hP, hacc, _ => by
    refine ⟨hP, hacc, fun q hq => Or.inl hq, ?_, by simp [paretoOuterTimed]⟩
    intro w h; simp [paretoOuterTimed]
  | pl :: rest, acc, steps, hP, hacc, hpls => by
    have hpl := hpls pl List.mem_cons_self
    obtain ⟨hP1, hacc1, hsub1, hcov1, hst1⟩ :=
      paretoInnerTimed_spec pl B hpl allPrev acc steps hP hacc hall
    obtain ⟨hPf, haccf, hsubf, hcovf, hstf⟩ :=
      paretoOuterTimed_spec allPrev B hall rest
        (paretoInnerTimed pl allPrev acc steps).1 (paretoInnerTimed pl allPrev acc steps).2
        hP1 hacc1 (fun q hq => hpls q (List.mem_cons_of_mem pl hq))
    refine ⟨hPf, haccf, ?_, ?_, ?_⟩
    · intro q hq
      rcases hsubf q hq with hq1 | ⟨pl', hpl', pb, hpb, hEq⟩
      · rcases hsub1 q hq1 with hq0 | ⟨pb, hpb, hEq⟩
        · exact Or.inl hq0
        · exact Or.inr ⟨pl, List.mem_cons_self, pb, hpb, hEq⟩
      · exact Or.inr ⟨pl', List.mem_cons_of_mem pl hpl', pb, hpb, hEq⟩
    · intro w h
      dsimp only [paretoOuterTimed]
      rw [hcovf w h, hcov1 w h]
      constructor
      · rintro ((hacc0 | ⟨pb, hpb, hEq⟩) | ⟨pl', hpl', pb, hpb, hEq⟩)
        · exact Or.inl hacc0
        · exact Or.inr ⟨pl, List.mem_cons_self, pb, hpb, hEq⟩
        · exact Or.inr ⟨pl', List.mem_cons_of_mem pl hpl', pb, hpb, hEq⟩
      · rintro (hacc0 | ⟨pl', hpl', pb, hpb, hEq⟩)
        · exact Or.inl (Or.inl hacc0)
        · rcases List.mem_cons.1 hpl' with rfl | hpl'r
          · exact Or.inl (Or.inr ⟨pb, hpb, hEq⟩)
          · exact Or.inr ⟨pl', hpl'r, pb, hpb, hEq⟩
    · dsimp [paretoOuterTimed]
      nlinarith

private theorem computeParetoPairsTimed_invariant : ∀ k : ℕ,
    let r := computeParetoPairsTimed (k + 1)
    IsParetoList r.1 ∧
    (∀ q ∈ r.1, ∃ p : Sym12Plan (k + 1), q = (p.width, p.height)) ∧
    (∀ w h : ℕ, (∃ q ∈ r.1, q.1 ≤ w ∧ q.2 ≤ h) ↔
      ∃ p : Sym12Plan (k + 1), p.width ≤ w ∧ p.height ≤ h) ∧
    r.2 ≤ 10 * 27 ^ k
  | 0 => by
    refine ⟨List.pairwise_singleton _ _, ?_, ?_, by simp [computeParetoPairsTimed]⟩
    · intro q hq; rw [List.mem_singleton.1 hq]; exact ⟨.base, rfl⟩
    · intro w h; simp only [computeParetoPairsTimed, List.mem_singleton, exists_eq_left]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨.base, h1, h2⟩
      · rintro ⟨p, h1, h2⟩; cases p with | base => exact ⟨h1, h2⟩
  | k + 1 => by
    obtain ⟨hPprev, hsymPrev, hcovPrev, hstPrev⟩ := computeParetoPairsTimed_invariant k
    let prev := (computeParetoPairsTimed (k + 1)).1
    have hall : ∀ q ∈ prev, 1 ≤ q.1 ∧ q.1 ≤ 3 ^ k ∧ 1 ≤ q.2 ∧ q.2 ≤ 3 ^ k := by
      intro q hq
      obtain ⟨p, rfl⟩ := hsymPrev q hq
      obtain ⟨hw, hh⟩ := p.size_le_pow
      exact ⟨p.width_pos, hw, p.height_pos, hh⟩
    have hprev_len : prev.length ≤ 3 ^ k :=
      isParetoList_length_le hPprev (fun q hq => ⟨(hall q hq).1, (hall q hq).2.1⟩)
    obtain ⟨hPcur, _, hsubCur, hcovCur, hstCur⟩ :=
      paretoOuterTimed_spec prev (3 ^ k) hall prev [] 0 List.Pairwise.nil (by simp) hall
    refine ⟨hPcur, ?_, ?_, ?_⟩
    · intro q hq
      rcases hsubCur q hq with hnil | ⟨pl, hpl, pb, hpb, rfl | rfl⟩
      · exact absurd hnil List.not_mem_nil
      · obtain ⟨p1, rfl⟩ := hsymPrev pl hpl
        obtain ⟨p2, rfl⟩ := hsymPrev pb hpb
        exact ⟨.c1 p1 p2, c1Nat_sym12 p1 p2⟩
      · obtain ⟨p1, rfl⟩ := hsymPrev pl hpl
        obtain ⟨p2, rfl⟩ := hsymPrev pb hpb
        exact ⟨.c2 p1 p2, c2Nat_sym12 p1 p2⟩
    · intro w h
      change (∃ q ∈ (paretoStepTimed prev).1, q.1 ≤ w ∧ q.2 ≤ h) ↔ _
      rw [paretoStepTimed, hcovCur w h]
      simp only [List.not_mem_nil, false_and, exists_false, false_or]
      constructor
      · rintro ⟨pl, hpl, pb, hpb, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · obtain ⟨p1, rfl⟩ := hsymPrev pl hpl
          obtain ⟨p2, rfl⟩ := hsymPrev pb hpb
          rw [c1Nat_sym12] at h1 h2
          exact ⟨.c1 p1 p2, h1, h2⟩
        · obtain ⟨p1, rfl⟩ := hsymPrev pl hpl
          obtain ⟨p2, rfl⟩ := hsymPrev pb hpb
          rw [c2Nat_sym12] at h1 h2
          exact ⟨.c2 p1 p2, h1, h2⟩
      · rintro ⟨p, hpw, hph⟩
        cases p with
        | c1 p1 p2 =>
          obtain ⟨ql, hql, hql1, hql2⟩ := (hcovPrev p1.width p1.height).2 ⟨p1, le_rfl, le_rfl⟩
          obtain ⟨qb, hqb, hqb1, hqb2⟩ := (hcovPrev p2.width p2.height).2 ⟨p2, le_rfl, le_rfl⟩
          obtain ⟨p1', rfl⟩ := hsymPrev ql hql
          obtain ⟨p2', rfl⟩ := hsymPrev qb hqb
          refine ⟨(p1'.width, p1'.height), hql, (p2'.width, p2'.height), hqb, Or.inl ?_⟩
          rw [c1Nat_sym12]
          simp only [Sym12Plan.width_eq_two_mul_halfWidth_add_one, Sym12Plan.halfWidth_c1,
            Sym12Plan.height_c1] at hpw hph ⊢
          simp only [Sym12Plan.width_eq_two_mul_halfWidth_add_one] at hql1 hql2 hqb1 hqb2
          omega
        | c2 p1 p2 =>
          obtain ⟨ql, hql, hql1, hql2⟩ := (hcovPrev p1.width p1.height).2 ⟨p1, le_rfl, le_rfl⟩
          obtain ⟨qb, hqb, hqb1, hqb2⟩ := (hcovPrev p2.width p2.height).2 ⟨p2, le_rfl, le_rfl⟩
          obtain ⟨p1', rfl⟩ := hsymPrev ql hql
          obtain ⟨p2', rfl⟩ := hsymPrev qb hqb
          refine ⟨(p1'.width, p1'.height), hql, (p2'.width, p2'.height), hqb, Or.inr ?_⟩
          rw [c2Nat_sym12]
          simp only [Sym12Plan.width_eq_two_mul_halfWidth_add_one, Sym12Plan.halfWidth_c2,
            Sym12Plan.height_c2] at hpw hph ⊢
          simp only [Sym12Plan.width_eq_two_mul_halfWidth_add_one] at hql1 hql2 hqb1 hqb2
          omega
    · dsimp [computeParetoPairsTimed, paretoStepTimed]
      have hpow1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
      have h27 : 27 ^ (k + 1) = 27 * 27 ^ k := by ring
      have h3cube : (3 ^ k) ^ 3 = 27 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hsq : prev.length * prev.length ≤ (3 ^ k) ^ 2 := by nlinarith
      have hcube : prev.length * (prev.length * (3 ^ k)) ≤ (3 ^ k) ^ 3 := by nlinarith
      have hstCur' : (paretoOuterTimed prev prev [] 0).2 ≤
          1 + prev.length * (1 + prev.length * (6 * 3 ^ k + 5)) := by simpa using hstCur
      have h9 : (3 ^ k) ^ 2 ≤ (3 ^ k) ^ 3 := by nlinarith
      have h3 : 3 ^ k ≤ (3 ^ k) ^ 3 := by nlinarith
      have h1_27 : 1 ≤ 27 ^ k := Nat.one_le_pow k 27 (by decide)
      nlinarith

/-- Correctness of `computeParetoPairs` (`main.tex:230-238`; Covella et al. 2021, Lemma 5):
for every `l ≥ 1`, `(w, h) ∈ computeParetoPairs l` iff `(w, h)` is Pareto-optimal at level `l`. -/
theorem mem_computeParetoPairs_iff {l w h : ℕ} (hl : 1 ≤ l) :
    (w, h) ∈ computeParetoPairs l ↔ IsParetoOptimal l w h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  obtain ⟨hP, hsym, hcov, _⟩ := computeParetoPairsTimed_invariant k
  rw [isParetoOptimal_iff]
  constructor
  · intro hmem
    obtain ⟨p, hp⟩ := hsym (w, h) hmem
    have hpw : w = p.width := congrArg Prod.fst hp
    have hph : h = p.height := congrArg Prod.snd hp
    refine ⟨hpw ▸ hph ▸ p.treeFits, ?_⟩
    intro w' h' hww hhh harea hfit'
    obtain ⟨p', hp'w, hp'h⟩ := exists_sym12_of_treeFits hfit'
    obtain ⟨q, hq, hqw, hqh⟩ := (hcov w' h').2 ⟨p', hp'w, hp'h⟩
    have hq_le : q.1 ≤ w ∧ q.2 ≤ h := ⟨hqw.trans hww, hqh.trans hhh⟩
    have hq_eq : q = (w, h) := by
      rcases List.pairwise_iff_getElem.1 hP with hpw_get
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hmem
      dsimp [computeParetoPairs] at hjeq hj
      rcases lt_trichotomy i j with hij | rfl | hij
      · have := hpw_get i j hi hj hij; rw [hjeq] at this; omega
      · exact hjeq
      · have := hpw_get j i hj hi hij; rw [hjeq] at this; omega
    rw [hq_eq] at hqw hqh
    have : w' = w ∧ h' = h := ⟨le_antisymm hww hqw, le_antisymm hhh hqh⟩
    rw [this.1, this.2] at harea
    exact lt_irrefl _ harea
  · rintro ⟨hfit, hmin⟩
    obtain ⟨p, hpw, hph⟩ := exists_sym12_of_treeFits hfit
    obtain ⟨q, hq, hqw, hqh⟩ := (hcov w h).2 ⟨p, hpw, hph⟩
    obtain ⟨pq, hpq⟩ := hsym q hq
    have hqfit : TreeFits (k + 1) q.1 q.2 := by rw [hpq]; exact pq.treeFits
    have hq2_pos : 1 ≤ q.2 := by rw [hpq]; exact pq.height_pos
    have hq_eq : q = (w, h) := by
      have hw1 : 1 ≤ w := (treeFits_odd_pos hfit).2.2.1
      have hh1 : 1 ≤ h := (treeFits_odd_pos hfit).2.2.2
      by_contra hne
      have harea : q.1 * q.2 < w * h := by
        rcases lt_or_eq_of_le hqw with hlt | heqw
        · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (by omega))
            (Nat.mul_le_mul_left w hqh)
        · have hlt : q.2 < h := by
            rcases lt_or_eq_of_le hqh with hlt | heqh
            · exact hlt
            · exact absurd (Prod.ext heqw heqh) hne
          exact heqw ▸ Nat.mul_lt_mul_of_pos_left hlt (by omega)
      exact hmin q.1 q.2 hqw hqh harea hqfit
    rwa [← hq_eq]

/-- `computeParetoPairs l` has no duplicate entries. -/
theorem computeParetoPairs_nodup (l : ℕ) : (computeParetoPairs l).Nodup := by
  cases l with
  | zero => exact List.nodup_nil
  | succ k => exact isParetoList_nodup (computeParetoPairsTimed_invariant k).1

/-- Explicit polynomial-time upper bound (`main.tex:230-233`; Covella et al. 2021, Lemma 5):
the operation count of `computeParetoPairsTimed l` is at most `10 * (numNodes l) ^ 3`. -/
theorem computeParetoSteps_le {l : ℕ} (hl : 1 ≤ l) :
    computeParetoSteps l ≤ 10 * (numNodes l) ^ 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have hst := (computeParetoPairsTimed_invariant k).2.2.2
  have hpow : 3 ^ k ≤ numNodes (k + 1) := by
    have := pow_pred_le_numNodes (l := k + 1) (by omega)
    simpa using this
  have h27 : 27 ^ k = (3 ^ k) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hcube : (3 ^ k) ^ 3 ≤ (numNodes (k + 1)) ^ 3 := Nat.pow_le_pow_left hpow 3
  change (computeParetoPairsTimed (k + 1)).2 ≤ _
  omega

/-- Asymptotic polynomial-time statement (`main.tex:230-233`): `computeParetoSteps l = O(n^3)`
where `n = numNodes l`. -/
theorem computeParetoSteps_isBigO :
    (fun l => (computeParetoSteps l : ℝ)) =O[Filter.atTop]
      (fun l => ((numNodes l : ℝ) ^ (3 : ℕ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10, Filter.eventually_atTop.2 ⟨1, fun l hl => ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have h := computeParetoSteps_le hl
  exact_mod_cast h

/-! ## Explicit Small-Level Pareto-Optimal Grid Sizes (`main.tex:251-257`) -/

/-- At `l = 1`, the unique Pareto-optimal pair is `(1, 1)` (`main.tex:253`). -/
theorem isParetoOptimal_one_iff (w h : ℕ) :
    IsParetoOptimal 1 w h ↔ (w, h) = (1, 1) := by
  rw [← mem_computeParetoPairs_iff (by decide)]
  simp [computeParetoPairs, computeParetoPairsTimed]

/-- At `l = 2`, the unique Pareto-optimal pair is `(3, 2)` (`main.tex:254`). -/
theorem isParetoOptimal_two_iff (w h : ℕ) :
    IsParetoOptimal 2 w h ↔ (w, h) = (3, 2) := by
  rw [← mem_computeParetoPairs_iff (by decide)]
  have hval : computeParetoPairs 2 = [(3, 2)] := by decide
  rw [hval, List.mem_singleton]

/-- At `l = 3`, the Pareto-optimal pairs are `(5, 5)` (Construction 2) and `(7, 4)`
(Construction 1) (`main.tex:255-256`). -/
theorem isParetoOptimal_three_iff (w h : ℕ) :
    IsParetoOptimal 3 w h ↔ (w, h) = (5, 5) ∨ (w, h) = (7, 4) := by
  rw [← mem_computeParetoPairs_iff (by decide)]
  have hval : computeParetoPairs 3 = [(5, 5), (7, 4)] := by decide
  rw [hval, List.mem_cons, List.mem_singleton]

end Papers.arxiv_2506_09269
