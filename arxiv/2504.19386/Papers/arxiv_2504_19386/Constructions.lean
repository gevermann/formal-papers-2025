module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, Nikhil S. Mande,
   "Hardness of Finding Kings and Strong Kings", arXiv:2504.19386 (v1),
   https://arxiv.org/abs/2504.19386v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19386.Preliminaries

/-!
# Balanced Tournaments: Recursive $\Delta_n$ and Rotational $U_n$

Formalization of Section 3 of Ismaili Alaoui and Mande (`arXiv:2504.19386v1`), constructing two
families of balanced tournaments on odd vertex counts and establishing their structural and
symmetry properties:

1. **Recursive balanced tournament $\Delta_n$**:
   explicit adjacency relation `deltaAdj` and tournament `deltaTournament` on `Fin n`
   (`deltaTournament_adj_of_lt`, `deltaTournament_adj_of_gt`, `deltaTournament_isTournament`),
   recursive step embeddings `deltaEmbed`, `deltaLowerTop`, and `deltaUpperTop` from `Fin n` to
   `Fin (n + 2)` (`deltaEmbed_injective`, `deltaEmbed_lt_iff`, `eq_deltaEmbed_or_top`),
   verification of all four recursive orientation clauses (`deltaTournament_step_induce`,
   `deltaTournamentStepInduceIso`, `deltaTournament_step_upperTop_adj`,
   `deltaTournament_step_adj_lowerTop`, `deltaTournament_step_lowerTop_adj_upperTop`) and step
   uniqueness (`eq_deltaTournament_step_of_spec`), and Maurer's balancedness theorem
   (`isKing_deltaTournament`, `lemma_triangle_balanced`) for odd $n$.
2. **Rotational balanced tournament $U_n$ and cyclic symmetry**:
   explicit adjacency relation `universalAdj` and tournament `universalTournament` on `Fin n`
   (`universalTournament_isTournament`), forward/backward order, parity, and modular difference
   characterizations (`universalTournament_adj_of_lt`, `universalTournament_adj_of_gt`,
   `universalTournament_adj_iff_parity`, `universalTournament_adj_iff_sub_mod`), balancedness
   (`isKing_universalTournament`, `lemma_universal_balanced`), and cyclic-shift automorphism
   invariance (`lemma_universal_symmetry`, `universalTournament_adj_shift`, `universalShiftAut`,
   `universalShiftAut_apply`, `universalShiftAut_symm`, `universalTournament_twoStepCount_shift`,
   `universalTournament_isStrongKing_shift_iff`) for odd $n$.

## Main declarations

- `Papers.arxiv_2504_19386.deltaAdj`,
  `Papers.arxiv_2504_19386.deltaTournament`,
  `Papers.arxiv_2504_19386.deltaTournament_adj_of_lt`,
  `Papers.arxiv_2504_19386.deltaTournament_adj_of_gt`,
  `Papers.arxiv_2504_19386.deltaTournament_isTournament`: explicit definition and tournament
  property of $\Delta_n$.
- `Papers.arxiv_2504_19386.deltaEmbed`,
  `Papers.arxiv_2504_19386.deltaEmbed_injective`,
  `Papers.arxiv_2504_19386.deltaLowerTop`,
  `Papers.arxiv_2504_19386.deltaUpperTop`,
  `Papers.arxiv_2504_19386.eq_deltaEmbed_or_top`,
  `Papers.arxiv_2504_19386.deltaTournament_step_induce`,
  `Papers.arxiv_2504_19386.deltaTournamentStepInduceIso`,
  `Papers.arxiv_2504_19386.deltaTournament_step_upperTop_adj`,
  `Papers.arxiv_2504_19386.deltaTournament_step_adj_lowerTop`,
  `Papers.arxiv_2504_19386.deltaTournament_step_lowerTop_adj_upperTop`,
  `Papers.arxiv_2504_19386.eq_deltaTournament_step_of_spec`: recursive step decomposition and
  uniqueness for $\Delta_{n+2}$.
- `Papers.arxiv_2504_19386.isKing_deltaTournament`,
  `Papers.arxiv_2504_19386.lemma_triangle_balanced`: every vertex of $\Delta_n$ is a king and
  $\Delta_n$ is a balanced tournament for odd $n$.
- `Papers.arxiv_2504_19386.universalAdj`,
  `Papers.arxiv_2504_19386.universalTournament`,
  `Papers.arxiv_2504_19386.universalTournament_isTournament`,
  `Papers.arxiv_2504_19386.universalTournament_adj_of_lt`,
  `Papers.arxiv_2504_19386.universalTournament_adj_of_gt`,
  `Papers.arxiv_2504_19386.universalTournament_adj_iff_parity`,
  `Papers.arxiv_2504_19386.universalTournament_adj_iff_sub_mod`: explicit definition, tournament
  property, and adjacency characterizations of $U_n$.
- `Papers.arxiv_2504_19386.isKing_universalTournament`,
  `Papers.arxiv_2504_19386.lemma_universal_balanced`: every vertex of $U_n$ is a king and $U_n$
  is a balanced tournament for odd $n$.
- `Papers.arxiv_2504_19386.lemma_universal_symmetry`,
  `Papers.arxiv_2504_19386.universalTournament_adj_shift`,
  `Papers.arxiv_2504_19386.universalShiftAut`,
  `Papers.arxiv_2504_19386.universalShiftAut_apply`,
  `Papers.arxiv_2504_19386.universalShiftAut_symm`,
  `Papers.arxiv_2504_19386.universalTournament_twoStepCount_shift`,
  `Papers.arxiv_2504_19386.universalTournament_isStrongKing_shift_iff`: cyclic-shift invariance
  $\sigma(U_n, i) = U_n$ and automorphisms $\sigma_i \in \mathrm{Aut}(U_n)$ for odd $n$.

## Source correspondence

From `Sections/constructions.tex`:

- `\label{con:triangle}`: `deltaAdj`, `deltaTournament`, `deltaTournament_isTournament`,
  `deltaEmbed`, `deltaLowerTop`, `deltaUpperTop`, `deltaTournament_step_induce`,
  `deltaTournamentStepInduceIso`, `deltaTournament_step_upperTop_adj`,
  `deltaTournament_step_adj_lowerTop`, `deltaTournament_step_lowerTop_adj_upperTop`,
  `eq_deltaTournament_step_of_spec`.
- `\label{the:triangle-balanced}`: `isKing_deltaTournament`, `lemma_triangle_balanced`.
- `\label{con:universal}`: `universalAdj`, `universalTournament`,
  `universalTournament_isTournament`, `universalTournament_adj_of_lt`,
  `universalTournament_adj_of_gt`, `universalTournament_adj_iff_parity`,
  `universalTournament_adj_iff_sub_mod`.
- `\label{the:universal-balanced}`: `isKing_universalTournament`, `lemma_universal_balanced`.
- `\label{lm:symmetry}`: `lemma_universal_symmetry`, `universalTournament_adj_shift`,
  `universalShiftAut`, `universalShiftAut_apply`, `universalShiftAut_symm`,
  `universalTournament_twoStepCount_shift`, `universalTournament_isStrongKing_shift_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_19386

/-! ### 1. Recursive Balanced Tournament $\Delta_n$ -/

section DeltaTournament

/-- Adjacency predicate for the recursive tournament $\Delta_n$ on `Fin n`: for `u < v`, an arc
`u → v` is present iff `v` is odd or `v = u + 1`; for `v < u`, an arc `u → v` is present iff `u`
is even and `u ≠ v + 1`. -/
def deltaAdj (n : ℕ) (u v : Fin n) : Prop :=
  (u < v ∧ (v.1 % 2 = 1 ∨ u.1 + 1 = v.1)) ∨
    (v < u ∧ ¬ (u.1 % 2 = 1 ∨ v.1 + 1 = u.1))

/-- Definitional unfolding of `deltaAdj`. -/
lemma deltaAdj_def (n : ℕ) (u v : Fin n) :
    deltaAdj n u v =
      ((u < v ∧ (v.1 % 2 = 1 ∨ u.1 + 1 = v.1)) ∨
        (v < u ∧ ¬ (u.1 % 2 = 1 ∨ v.1 + 1 = u.1))) := rfl

/-- The $n$-vertex recursive tournament $\Delta_n$ on `Fin n`. -/
def deltaTournament (n : ℕ) : Digraph (Fin n) where
  Adj := deltaAdj n

/-- Definitional unfolding of `deltaTournament`. -/
lemma deltaTournament_def (n : ℕ) :
    deltaTournament n = ⟨deltaAdj n⟩ := rfl

/-- Adjacency characterization of `deltaTournament n`. -/
@[simp, grind =]
theorem deltaTournament_adj (n : ℕ) (u v : Fin n) :
    (deltaTournament n).Adj u v ↔ deltaAdj n u v := Iff.rfl

/-- Decidable adjacency instance for `deltaTournament n`. -/
instance instDecidableRelDeltaTournamentAdj (n : ℕ) :
    DecidableRel (deltaTournament n).Adj :=
  fun u v ↦ by
    dsimp only [deltaTournament, deltaAdj]
    infer_instance

/-- Forward-pair adjacency in `deltaTournament n` for `u < v`. -/
theorem deltaTournament_adj_of_lt {n : ℕ} {u v : Fin n} (h : u < v) :
    (deltaTournament n).Adj u v ↔ v.1 % 2 = 1 ∨ u.1 + 1 = v.1 := by
  simp [deltaAdj, h, not_lt_of_gt h]

/-- Reverse-pair adjacency in `deltaTournament n` for `v < u`. -/
theorem deltaTournament_adj_of_gt {n : ℕ} {u v : Fin n} (h : v < u) :
    (deltaTournament n).Adj u v ↔ ¬ (u.1 % 2 = 1 ∨ v.1 + 1 = u.1) := by
  simp [deltaAdj, h, not_lt_of_gt h]

/-- For every `n : ℕ`, `deltaTournament n` is a tournament on `Fin n`. -/
theorem deltaTournament_isTournament (n : ℕ) :
    (deltaTournament n).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun v hv ↦ by simp [deltaAdj] at hv, fun u v hne ↦ ?_⟩
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · rw [deltaTournament_adj_of_lt hlt, deltaTournament_adj_of_gt hlt, not_not]
  · exact (hne rfl).elim
  · rw [deltaTournament_adj_of_gt hgt, deltaTournament_adj_of_lt hgt]

/-- Canonical inclusion of `Fin n` into the lower `n` vertices `[n]_0` of `Fin (n + 2)`. -/
def deltaEmbed (n : ℕ) (v : Fin n) : Fin (n + 2) := ⟨v.1, by omega⟩

/-- Definitional unfolding of `deltaEmbed`. -/
lemma deltaEmbed_def (n : ℕ) (v : Fin n) :
    deltaEmbed n v = ⟨v.1, by omega⟩ := rfl

/-- Underlying natural-number value of `deltaEmbed n v`. -/
@[simp]
theorem deltaEmbed_val (n : ℕ) (v : Fin n) : (deltaEmbed n v).1 = v.1 := rfl

/-- The inclusion `deltaEmbed n` is injective. -/
theorem deltaEmbed_injective (n : ℕ) : Function.Injective (deltaEmbed n) :=
  fun _ _ h ↦ Fin.ext (congrArg (fun x : Fin (n + 2) ↦ x.1) h)

/-- Strict order reflection and preservation along `deltaEmbed n`. -/
@[simp]
theorem deltaEmbed_lt_iff {n : ℕ} (u v : Fin n) :
    deltaEmbed n u < deltaEmbed n v ↔ u < v := Iff.rfl

/-- The penultimate vertex `(n + 2) - 2 = n` added in the recursive step for $\Delta_{n+2}$. -/
def deltaLowerTop (n : ℕ) : Fin (n + 2) := ⟨n, by omega⟩

/-- Definitional unfolding of `deltaLowerTop`. -/
lemma deltaLowerTop_def (n : ℕ) :
    deltaLowerTop n = ⟨n, by omega⟩ := rfl

/-- Underlying natural-number value of `deltaLowerTop n`. -/
@[simp]
theorem deltaLowerTop_val (n : ℕ) : (deltaLowerTop n).1 = n := rfl

/-- The top vertex `(n + 2) - 1 = n + 1` added in the recursive step for $\Delta_{n+2}$. -/
def deltaUpperTop (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩

/-- Definitional unfolding of `deltaUpperTop`. -/
lemma deltaUpperTop_def (n : ℕ) :
    deltaUpperTop n = ⟨n + 1, by omega⟩ := rfl

/-- Underlying natural-number value of `deltaUpperTop n`. -/
@[simp]
theorem deltaUpperTop_val (n : ℕ) : (deltaUpperTop n).1 = n + 1 := rfl

/-- Every vertex of `Fin (n + 2)` is either an embedded vertex from `Fin n`, `deltaLowerTop n`,
or `deltaUpperTop n`. -/
theorem eq_deltaEmbed_or_top {n : ℕ} (w : Fin (n + 2)) :
    (∃ v : Fin n, w = deltaEmbed n v) ∨ w = deltaLowerTop n ∨ w = deltaUpperTop n := by
  by_cases hlt : w.1 < n
  · exact .inl ⟨⟨w.1, hlt⟩, Fin.ext rfl⟩
  · by_cases heq : w.1 = n
    · exact .inr (.inl (Fin.ext heq))
    · refine .inr (.inr (Fin.ext ?_))
      simp only [deltaUpperTop_val]
      omega

/-- The subdigraph of $\Delta_{n+2}$ induced on the embedded vertices `Fin n` is $\Delta_n$. -/
theorem deltaTournament_step_induce {n : ℕ} (u v : Fin n) :
    (deltaTournament (n + 2)).Adj (deltaEmbed n u) (deltaEmbed n v) ↔
      (deltaTournament n).Adj u v := Iff.rfl

/-- Canonical digraph isomorphism between `deltaTournament n` and the induced subdigraph of
`deltaTournament (n + 2)` on `{w : Fin (n + 2) | w.1 < n}`. -/
def deltaTournamentStepInduceIso (n : ℕ) :
    (deltaTournament n).Iso ((deltaTournament (n + 2)).induce {w : Fin (n + 2) | w.1 < n}) where
  toFun v := ⟨deltaEmbed n v, v.2⟩
  invFun w := ⟨w.1.1, w.2⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)
  map_rel_iff' {u v} := by
    rw [Digraph.induce_adj]
    exact deltaTournament_step_induce u v

/-- Forward evaluation of `deltaTournamentStepInduceIso n` embeds `v : Fin n` as `deltaEmbed n v`.
-/
@[simp, grind =]
theorem deltaTournamentStepInduceIso_apply (n : ℕ) (v : Fin n) :
    (deltaTournamentStepInduceIso n v).1 = deltaEmbed n v := rfl

/-- Inverse evaluation of `deltaTournamentStepInduceIso n` projects back to `Fin n`. -/
@[simp, grind =]
theorem deltaTournamentStepInduceIso_symm_apply (n : ℕ)
    (w : {w : Fin (n + 2) | w.1 < n}) :
    ((deltaTournamentStepInduceIso n).symm w).1 = w.1.1 := rfl

/-- For odd `n`, the top vertex `deltaUpperTop n` dominates every embedded vertex `deltaEmbed n v`.
-/
theorem deltaTournament_step_upperTop_adj {n : ℕ} (hn : Odd n) (v : Fin n) :
    (deltaTournament (n + 2)).Adj (deltaUpperTop n) (deltaEmbed n v) := by
  have hlt : deltaEmbed n v < deltaUpperTop n := Fin.lt_def.mpr (by simp)
  rw [deltaTournament_adj_of_gt hlt]
  have hn_odd : n % 2 = 1 := Nat.odd_iff.mp hn
  simp only [deltaUpperTop_val, deltaEmbed_val]
  omega

/-- For odd `n`, no embedded vertex `deltaEmbed n v` dominates `deltaUpperTop n`. -/
theorem deltaTournament_step_not_adj_upperTop {n : ℕ} (hn : Odd n) (v : Fin n) :
    ¬ (deltaTournament (n + 2)).Adj (deltaEmbed n v) (deltaUpperTop n) :=
  (deltaTournament_isTournament (n + 2)).isOriented.not_adj_symm
    (deltaTournament_step_upperTop_adj hn v)

/-- For odd `n`, every embedded vertex `deltaEmbed n v` dominates `deltaLowerTop n`. -/
theorem deltaTournament_step_adj_lowerTop {n : ℕ} (hn : Odd n) (v : Fin n) :
    (deltaTournament (n + 2)).Adj (deltaEmbed n v) (deltaLowerTop n) := by
  have hlt : deltaEmbed n v < deltaLowerTop n := Fin.lt_def.mpr (by simp)
  rw [deltaTournament_adj_of_lt hlt]
  left
  exact Nat.odd_iff.mp hn

/-- For odd `n`, `deltaLowerTop n` does not dominate any embedded vertex `deltaEmbed n v`. -/
theorem deltaTournament_step_not_lowerTop_adj {n : ℕ} (hn : Odd n) (v : Fin n) :
    ¬ (deltaTournament (n + 2)).Adj (deltaLowerTop n) (deltaEmbed n v) :=
  (deltaTournament_isTournament (n + 2)).isOriented.not_adj_symm
    (deltaTournament_step_adj_lowerTop hn v)

/-- In $\Delta_{n+2}$, the vertex `deltaLowerTop n` dominates `deltaUpperTop n`. -/
theorem deltaTournament_step_lowerTop_adj_upperTop (n : ℕ) :
    (deltaTournament (n + 2)).Adj (deltaLowerTop n) (deltaUpperTop n) := by
  have hlt : deltaLowerTop n < deltaUpperTop n := Fin.lt_def.mpr (by simp)
  rw [deltaTournament_adj_of_lt hlt]
  right
  rfl

/-- In $\Delta_{n+2}$, `deltaUpperTop n` does not dominate `deltaLowerTop n`. -/
theorem deltaTournament_step_not_upperTop_adj_lowerTop (n : ℕ) :
    ¬ (deltaTournament (n + 2)).Adj (deltaUpperTop n) (deltaLowerTop n) :=
  (deltaTournament_isTournament (n + 2)).isOriented.not_adj_symm
    (deltaTournament_step_lowerTop_adj_upperTop n)

private lemma eq_of_isTournament_imp {V : Type*} {T₁ T₂ : Digraph V}
    (h₁ : T₁.IsTournament) (h₂ : T₂.IsTournament)
    (himp : ∀ u v : V, T₁.Adj u v → T₂.Adj u v) : T₁ = T₂ := by
  ext u v
  refine ⟨himp u v, fun h2 ↦ ?_⟩
  rcases eq_or_ne u v with rfl | hne
  · exact (h₂.isLoopless.not_adj_self u h2).elim
  · exact (h₁.adj_iff_not_adj hne).mpr fun h1 ↦ h₂.isOriented.not_adj_symm h2 (himp v u h1)

/-- Uniqueness of the recursive step for $\Delta_{n+2}$: for odd `n`, any tournament on
`Fin (n + 2)` inducing `deltaTournament n` on `Fin n` and orienting the two top vertices
according to the recursive specification equals `deltaTournament (n + 2)`. -/
theorem eq_deltaTournament_step_of_spec {n : ℕ} (hn : Odd n) {T : Digraph (Fin (n + 2))}
    (hT : T.IsTournament)
    (h_ind : ∀ u v : Fin n, T.Adj (deltaEmbed n u) (deltaEmbed n v) ↔
      (deltaTournament n).Adj u v)
    (h_upper : ∀ v : Fin n, T.Adj (deltaUpperTop n) (deltaEmbed n v))
    (h_lower : ∀ v : Fin n, T.Adj (deltaEmbed n v) (deltaLowerTop n))
    (h_top : T.Adj (deltaLowerTop n) (deltaUpperTop n)) :
    T = deltaTournament (n + 2) := by
  refine eq_of_isTournament_imp hT (deltaTournament_isTournament (n + 2)) fun x y hadj ↦ ?_
  rcases eq_deltaEmbed_or_top x with ⟨u, rfl⟩ | rfl | rfl
  · rcases eq_deltaEmbed_or_top y with ⟨v, rfl⟩ | rfl | rfl
    · exact (deltaTournament_step_induce u v).mpr ((h_ind u v).mp hadj)
    · exact deltaTournament_step_adj_lowerTop hn u
    · exact (hT.isOriented.not_adj_symm hadj (h_upper u)).elim
  · rcases eq_deltaEmbed_or_top y with ⟨v, rfl⟩ | rfl | rfl
    · exact (hT.isOriented.not_adj_symm hadj (h_lower v)).elim
    · exact (hT.isLoopless.not_adj_self _ hadj).elim
    · exact deltaTournament_step_lowerTop_adj_upperTop n
  · rcases eq_deltaEmbed_or_top y with ⟨v, rfl⟩ | rfl | rfl
    · exact deltaTournament_step_upperTop_adj hn v
    · exact (hT.isOriented.not_adj_symm hadj h_top).elim
    · exact (hT.isLoopless.not_adj_self _ hadj).elim

private lemma isKing_deltaTournament_step {m : ℕ} (hm : Odd m)
    (ih : ∀ u : Fin m, (deltaTournament m).IsKing u) (v : Fin (m + 2)) :
    (deltaTournament (m + 2)).IsKing v := by
  intro w
  rcases eq_deltaEmbed_or_top v with ⟨u, rfl⟩ | rfl | rfl
  · rcases eq_deltaEmbed_or_top w with ⟨u', rfl⟩ | rfl | rfl
    · rcases ih u u' with rfl | hadj | ⟨z, huz, hzu⟩
      · exact .inl rfl
      · exact .inr (.inl ((deltaTournament_step_induce u u').mpr hadj))
      · exact .inr (.inr ⟨deltaEmbed m z,
          (deltaTournament_step_induce u z).mpr huz,
          (deltaTournament_step_induce z u').mpr hzu⟩)
    · exact .inr (.inl (deltaTournament_step_adj_lowerTop hm u))
    · exact .inr (.inr ⟨deltaLowerTop m,
        deltaTournament_step_adj_lowerTop hm u,
        deltaTournament_step_lowerTop_adj_upperTop m⟩)
  · rcases eq_deltaEmbed_or_top w with ⟨u', rfl⟩ | rfl | rfl
    · exact .inr (.inr ⟨deltaUpperTop m,
        deltaTournament_step_lowerTop_adj_upperTop m,
        deltaTournament_step_upperTop_adj hm u'⟩)
    · exact .inl rfl
    · exact .inr (.inl (deltaTournament_step_lowerTop_adj_upperTop m))
  · rcases eq_deltaEmbed_or_top w with ⟨u', rfl⟩ | rfl | rfl
    · exact .inr (.inl (deltaTournament_step_upperTop_adj hm u'))
    · let z₀ : Fin m := ⟨0, hm.pos⟩
      exact .inr (.inr ⟨deltaEmbed m z₀,
        deltaTournament_step_upperTop_adj hm z₀,
        deltaTournament_step_adj_lowerTop hm z₀⟩)
    · exact .inl rfl

/-- Every vertex in $\Delta_n$ is a king whenever $n$ is odd. -/
theorem isKing_deltaTournament {n : ℕ} (hn : Odd n) (v : Fin n) :
    (deltaTournament n).IsKing v := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hne
    · intro w
      exact .inl (Subsingleton.elim w v)
    · have hn_odd : n % 2 = 1 := Nat.odd_iff.mp hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm : Odd m := Nat.odd_iff.mpr (by omega)
      exact isKing_deltaTournament_step hm (ih m (by omega) hm) v

/-- For every odd positive integer $n$, $\Delta_n$ is a balanced tournament. -/
theorem lemma_triangle_balanced {n : ℕ} (hn : Odd n) :
    IsBalancedTournament (deltaTournament n) :=
  ⟨deltaTournament_isTournament n, isKing_deltaTournament hn⟩

end DeltaTournament

/-! ### 2. Rotational Balanced Tournament $U_n$ and Cyclic Symmetry -/

section UniversalTournament

/-- Adjacency predicate for the rotational tournament $U_n$ on `Fin n`: for `i < j`, an arc
`i → j` is present iff `i + j` is odd; for `j < i`, an arc `i → j` is present iff `i + j` is
even. -/
def universalAdj (n : ℕ) (i j : Fin n) : Prop :=
  (i < j ∧ (i.1 + j.1) % 2 = 1) ∨ (j < i ∧ (i.1 + j.1) % 2 = 0)

/-- Definitional unfolding of `universalAdj`. -/
lemma universalAdj_def (n : ℕ) (i j : Fin n) :
    universalAdj n i j =
      ((i < j ∧ (i.1 + j.1) % 2 = 1) ∨ (j < i ∧ (i.1 + j.1) % 2 = 0)) := rfl

/-- The $n$-vertex rotational tournament $U_n$ on `Fin n`. -/
def universalTournament (n : ℕ) : Digraph (Fin n) where
  Adj := universalAdj n

/-- Definitional unfolding of `universalTournament`. -/
lemma universalTournament_def (n : ℕ) :
    universalTournament n = ⟨universalAdj n⟩ := rfl

/-- Adjacency characterization of `universalTournament n`. -/
@[simp, grind =]
theorem universalTournament_adj (n : ℕ) (i j : Fin n) :
    (universalTournament n).Adj i j ↔ universalAdj n i j := Iff.rfl

/-- Decidable adjacency instance for `universalTournament n`. -/
instance instDecidableRelUniversalTournamentAdj (n : ℕ) :
    DecidableRel (universalTournament n).Adj :=
  fun i j ↦ by
    dsimp only [universalTournament, universalAdj]
    infer_instance

/-- Forward-pair adjacency in `universalTournament n` for `i < j`. -/
theorem universalTournament_adj_of_lt {n : ℕ} {i j : Fin n} (h : i < j) :
    (universalTournament n).Adj i j ↔ (i.1 + j.1) % 2 = 1 := by
  simp [universalAdj, h, not_lt_of_gt h]

/-- Reverse-pair adjacency in `universalTournament n` for `j < i`. -/
theorem universalTournament_adj_of_gt {n : ℕ} {i j : Fin n} (h : j < i) :
    (universalTournament n).Adj i j ↔ (i.1 + j.1) % 2 = 0 := by
  simp [universalAdj, h, not_lt_of_gt h]

/-- For every `n : ℕ`, `universalTournament n` is a tournament on `Fin n`. -/
theorem universalTournament_isTournament (n : ℕ) :
    (universalTournament n).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun v hv ↦ by simp [universalAdj] at hv, fun i j hne ↦ ?_⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [universalTournament_adj_of_lt hlt, universalTournament_adj_of_gt hlt]
    omega
  · exact (hne rfl).elim
  · rw [universalTournament_adj_of_gt hgt, universalTournament_adj_of_lt hgt]
    omega

/-- Parity characterization of adjacency in $U_n$: vertex `i` dominates all smaller vertices of
the same parity and all larger vertices of the opposite parity. -/
theorem universalTournament_adj_iff_parity {n : ℕ} (i j : Fin n) :
    (universalTournament n).Adj i j ↔
      (j < i ∧ j.1 % 2 = i.1 % 2) ∨ (i < j ∧ j.1 % 2 ≠ i.1 % 2) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [universalTournament_adj_of_lt hlt]
    have hnot : ¬ j < i := not_lt_of_gt hlt
    simp only [hlt, hnot, false_and, true_and, false_or]
    omega
  · simp [universalAdj]
  · rw [universalTournament_adj_of_gt hgt]
    have hnot : ¬ i < j := not_lt_of_gt hgt
    simp only [hgt, hnot, false_and, true_and, or_false]
    omega

/-- Cyclic-difference characterization of adjacency in $U_n$ for odd `n`: `i → j` holds if and
only if the clockwise modular distance `(j - i) mod n` is odd. -/
theorem universalTournament_adj_iff_sub_mod {n : ℕ} (hn : Odd n) (i j : Fin n) :
    (universalTournament n).Adj i j ↔ ((j.1 + n - i.1) % n) % 2 = 1 := by
  have hn_odd : n % 2 = 1 := Nat.odd_iff.mp hn
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [universalTournament_adj_of_lt hlt]
    have hij : i.1 < j.1 := hlt
    have hsplit : j.1 + n - i.1 = (j.1 - i.1) + n := by omega
    have hmod : (j.1 + n - i.1) % n = j.1 - i.1 := by
      rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega
  · simp [universalAdj]
  · rw [universalTournament_adj_of_gt hgt]
    have hji : j.1 < i.1 := hgt
    have hmod : (j.1 + n - i.1) % n = j.1 + n - i.1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    omega

/-- Every vertex in $U_n$ is a king whenever $n$ is odd. -/
theorem isKing_universalTournament {n : ℕ} (hn : Odd n) (v : Fin n) :
    (universalTournament n).IsKing v := by
  intro w
  rcases eq_or_ne w v with rfl | hwv
  · exact .inl rfl
  by_cases hvw : (universalTournament n).Adj v w
  · exact .inr (.inl hvw)
  refine .inr (.inr ?_)
  by_cases hlt : v.1 + 1 < n
  · let v' : Fin n := ⟨v.1 + 1, hlt⟩
    have hvv' : (universalTournament n).Adj v v' := by
      rw [universalTournament_adj_iff_parity]
      right
      refine ⟨Fin.lt_def.mpr (by dsimp [v']; omega), ?_⟩
      dsimp [v']; omega
    have hv'w : (universalTournament n).Adj v' w := by
      rw [universalTournament_adj_iff_parity] at hvw ⊢
      have hne_val : w.1 ≠ v.1 := Fin.val_ne_of_ne hwv
      rcases lt_or_gt_of_ne hne_val with hwlt | hvlt
      · left
        have hpar : w.1 % 2 ≠ v.1 % 2 := by
          intro hsame
          exact hvw (.inl ⟨Fin.lt_def.mpr hwlt, hsame⟩)
        refine ⟨Fin.lt_def.mpr (by dsimp [v']; omega), ?_⟩
        dsimp [v']; omega
      · right
        have hpar : w.1 % 2 = v.1 % 2 := by
          by_contra hdiff
          exact hvw (.inr ⟨Fin.lt_def.mpr hvlt, hdiff⟩)
        refine ⟨Fin.lt_def.mpr (by dsimp [v']; omega), ?_⟩
        dsimp [v']; omega
    exact ⟨v', hvv', hv'w⟩
  · have hn_odd : n % 2 = 1 := Nat.odd_iff.mp hn
    have hv_eq : v.1 = n - 1 := by omega
    let z : Fin n := ⟨0, hn.pos⟩
    have hvz : (universalTournament n).Adj v z := by
      rw [universalTournament_adj_iff_parity]
      left
      refine ⟨Fin.lt_def.mpr (by dsimp [z]; omega), ?_⟩
      dsimp [z]; omega
    have hzw : (universalTournament n).Adj z w := by
      rw [universalTournament_adj_iff_parity] at hvw ⊢
      have hne_val : w.1 ≠ v.1 := Fin.val_ne_of_ne hwv
      have hwlt : w.1 < v.1 := by omega
      have hpar : w.1 % 2 ≠ v.1 % 2 := by
        intro hsame
        exact hvw (.inl ⟨Fin.lt_def.mpr hwlt, hsame⟩)
      right
      refine ⟨Fin.lt_def.mpr (by dsimp [z]; omega), ?_⟩
      dsimp [z]; omega
    exact ⟨z, hvz, hzw⟩

/-- For every odd positive integer $n$, $U_n$ is a balanced tournament. -/
theorem lemma_universal_balanced {n : ℕ} (hn : Odd n) :
    IsBalancedTournament (universalTournament n) :=
  ⟨universalTournament_isTournament n, isKing_universalTournament hn⟩

private lemma coe_natMod_of_pos {m : ℤ} {n : ℕ} (hn : 0 < n) :
    ((Int.natMod m n : ℕ) : ℤ) = m % (n : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg m (Nat.cast_ne_zero.mpr hn.ne'))

private lemma shift_sub_mod_eq {n : ℕ} (i : ℤ) (u v : Fin n) :
    ((cyclicShiftPerm n i v).1 + n - (cyclicShiftPerm n i u).1) % n =
      (v.1 + n - u.1) % n := by
  have hn : 0 < n := u.pos
  apply Nat.cast_injective (R := ℤ)
  rw [Int.natCast_emod, Int.natCast_emod,
    Nat.cast_sub (by have := (cyclicShiftPerm n i u).2; omega),
    Nat.cast_sub (by have := u.2; omega),
    Nat.cast_add, Nat.cast_add]
  simp only [cyclicShiftPerm_apply, cyclicShiftFun_val]
  rw [coe_natMod_of_pos hn, coe_natMod_of_pos hn]
  have h1 :
      (((v.1 : ℤ) + i) % (n : ℤ) + (n : ℤ) - ((u.1 : ℤ) + i) % (n : ℤ)) % (n : ℤ) =
        ((v.1 : ℤ) - (u.1 : ℤ)) % (n : ℤ) := by
    rw [add_sub_right_comm, Int.add_emod_right, ← Int.sub_emod, add_sub_add_right_eq_sub]
  have h2 :
      ((v.1 : ℤ) + (n : ℤ) - (u.1 : ℤ)) % (n : ℤ) =
        ((v.1 : ℤ) - (u.1 : ℤ)) % (n : ℤ) := by
    rw [add_sub_right_comm, Int.add_emod_right]
  rw [h1, h2]

/-- Cyclic relabelling $\sigma(U_n, i)$ leaves $U_n$ invariant for every odd `n` and `i : ℤ`. -/
theorem lemma_universal_symmetry {n : ℕ} (hn : Odd n) (i : ℤ) :
    relabelShift (universalTournament n) i = universalTournament n := by
  ext u v
  rw [relabelShift_adj, universalTournament_adj_iff_sub_mod hn,
    universalTournament_adj_iff_sub_mod hn, shift_sub_mod_eq (-i) u v]

/-- Cyclic shifts preserve and reflect adjacency in $U_n$ for odd `n`. -/
theorem universalTournament_adj_shift {n : ℕ} (hn : Odd n) (i : ℤ) (u v : Fin n) :
    (universalTournament n).Adj (cyclicShiftPerm n i u) (cyclicShiftPerm n i v) ↔
      (universalTournament n).Adj u v := by
  rw [← relabelShift_adj_shift (universalTournament n) i u v, lemma_universal_symmetry hn i]

/-- Cyclic shift $\sigma_i$ as a digraph automorphism of $U_n$ for odd `n`. -/
def universalShiftAut {n : ℕ} (hn : Odd n) (i : ℤ) :
    (universalTournament n).Iso (universalTournament n) where
  toEquiv := cyclicShiftPerm n i
  map_rel_iff' {u v} := universalTournament_adj_shift hn i u v

/-- Forward evaluation of `universalShiftAut hn i` agrees with `cyclicShiftPerm n i`. -/
@[simp, grind =]
theorem universalShiftAut_apply {n : ℕ} (hn : Odd n) (i : ℤ) (v : Fin n) :
    universalShiftAut hn i v = cyclicShiftPerm n i v := rfl

/-- The inverse automorphism of `universalShiftAut hn i` is `universalShiftAut hn (-i)`. -/
@[simp]
theorem universalShiftAut_symm {n : ℕ} (hn : Odd n) (i : ℤ) :
    (universalShiftAut hn i).symm = universalShiftAut hn (-i) := by
  refine RelIso.ext fun v ↦ ?_
  change (cyclicShiftPerm n i).symm v = cyclicShiftPerm n (-i) v
  rw [cyclicShiftPerm_symm]

/-- Cyclic shifts preserve two-step directed path counts in $U_n$ for odd `n`. -/
theorem universalTournament_twoStepCount_shift {n : ℕ} (hn : Odd n) (i : ℤ) (u v : Fin n) :
    (universalTournament n).twoStepCount (cyclicShiftPerm n i u) (cyclicShiftPerm n i v) =
      (universalTournament n).twoStepCount u v :=
  (universalShiftAut hn i).twoStepCount_eq u v

/-- Cyclic shifts preserve and reflect strong kings in $U_n$ for odd `n`. -/
theorem universalTournament_isStrongKing_shift_iff {n : ℕ} (hn : Odd n) (i : ℤ) (v : Fin n) :
    (universalTournament n).IsStrongKing (cyclicShiftPerm n i v) ↔
      (universalTournament n).IsStrongKing v :=
  (universalShiftAut hn i).isStrongKing_iff

end UniversalTournament

end Papers.arxiv_2504_19386

end
