module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Constructive Limits of
   Cantor's Diagonal Method: Countability, Enumerability, and the Impossibility of Exhausting
   the Continuum", arXiv:2503.18575 (v1), https://arxiv.org/abs/2503.18575. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2503_18575.IterativeHierarchy

/-!
# Computable Enumerability and Non-Computable Sequences

This module formalizes Section 6 (`Enumerability and Non-Computability`) of Stanislav Semenov's
paper *Constructive Limits of Cantor's Diagonal Method: Countability, Enumerability, and the
Impossibility of Exhausting the Continuum* (`arXiv:2503.18575v1`).

We define the set `computableSeqs` (`ℛ`) of all computable infinite binary sequences
`f : ℕ → Bool`, prove that `computableSeqs` is closed under classical and permuted
diagonalization, establish effective computable enumerability and `⊆ computableSeqs` for the
scoped effective diagonal iteration `effDiagEnum` / `effDiagLimitSet` starting from any
computable enumeration `e₀`, document and refute the overbroad Section 4/6 claims for arbitrary
`x` and `X₁ = X ∪ Y` via explicit counterexamples, and prove that `computableSeqs` is countable
(`Cardinal.mk computableSeqs = ℵ₀`) while `ℕ → Bool` has continuum cardinality (`𝔠`), yielding
continuum-many non-computable binary sequences.

## Main declarations

- `Papers.«arxiv-2503.18575».computableSeqs`: set `ℛ` of computable binary sequences `ℕ → Bool`.
- `Papers.«arxiv-2503.18575».computable_cantorDiag`: computability of `cantorDiag x` from
  `Computable₂ x`.
- `Papers.«arxiv-2503.18575».computable_permDiag`: computability of `permDiag x π.toPerm` from
  `Computable₂ x` and `π : ComputablePerm`.
- `Papers.«arxiv-2503.18575».permDiagSet_subset_computableSeqs`: `permDiagSet x ⊆ computableSeqs`
  when `Computable₂ x`.
- `Papers.«arxiv-2503.18575».effDiagEnum`: effective stage-by-stage diagonal enumeration
  preserving `Computable₂`.
- `Papers.«arxiv-2503.18575».exists_computable₂_enum_effDiagLimitSet`: existence of a computable
  2-variable enumeration `E` with `Set.range E = effDiagLimitSet e₀`.
- `Papers.«arxiv-2503.18575».effDiagLimitSet_subset_computableSeqs`: `X_∞^eff ⊆ computableSeqs`.
- `Papers.«arxiv-2503.18575».exists_range_subset_computableSeqs_limitDiagSet_not_subset`:
  counterexample showing `limitDiagSet x ⊆ computableSeqs` fails when `Set.range x ⊆ computableSeqs`
  without `Computable₂ x`.
- `Papers.«arxiv-2503.18575».not_computable₂_enum_initialUnion_paritySampleMatrix`: counterexample
  showing `iterDiagSet paritySampleMatrix 0` (`X₁ = X ∪ Y`) is not computably enumerable even
  though `Computable₂ paritySampleMatrix`.
- `Papers.«arxiv-2503.18575».countable_computableSeqs`: `computableSeqs.Countable`.
- `Papers.«arxiv-2503.18575».cardinal_computableSeqs`: `Cardinal.mk computableSeqs = ℵ₀`.
- `Papers.«arxiv-2503.18575».exists_noncomputable_seq`: `∃ f : ℕ → Bool, ¬ Computable f`.
- `Papers.«arxiv-2503.18575».cardinal_noncomputableSeqs`:
  `Cardinal.mk ↥(Set.univ \ computableSeqs) = 𝔠`.

## Source correspondence

- `main.tex`, Section 6 (`Enumerability and Non-Computability`,
  lines 182–194): `computableSeqs`, `computable_cantorDiag`, `cantorDiag_mem_computableSeqs`,
  `computable_permDiag`, `permDiagSet_subset_computableSeqs`, `initialUnion_subset_computableSeqs`,
  `effDiagEnum`, `computable₂_effDiagEnum`, `effDiagSet_strictMono`, `effDiagLimitSet`,
  `exists_computable₂_enum_effDiagLimitSet`, `effDiagLimitSet_subset_computableSeqs`,
  `effDiagLimitSet_countable`, `cardinal_effDiagLimitSet`,
  `exists_range_subset_computableSeqs_limitDiagSet_not_subset`,
  `not_computable₂_enum_initialUnion_paritySampleMatrix`,
  `countable_computableSeqs`, `cardinal_computableSeqs`, `computableSeqs_ssubset_univ`,
  `exists_noncomputable_seq`, `cardinal_noncomputableSeqs`.

## Formalization notes

In `main.tex`, Section 4 (line 159) asserts that each `w_n` is
constructively obtained and uniquely determined by the bare set `X_n`, and Section 6 (lines
184–188) asserts for the sets `X_n` and `X_∞` of Section 4 (`X₁ = X ∪ Y`) that each `X_n` and
`X_∞` is constructively enumerable and satisfies `X_∞ ⊂ ℛ`. Two counterexamples demonstrate why
this requires scoping to an explicit computable enumeration `e₀`
(`effDiagEnum` / `effDiagLimitSet`):
1. Under Section 1's standing assumption (`x : ℕ → (ℕ → Bool)` merely countable), even if every row
   `x i` lies in `computableSeqs`, `limitDiagSet x ⊆ computableSeqs` fails when `Set.range x =
   computableSeqs`, since `setDiag (iterDiagSet x 0)` lies outside `computableSeqs`
   (`exists_range_subset_computableSeqs_limitDiagSet_not_subset`).
2. Even when `x` is computable (`Computable₂ x`), the initial union `X₁ = Set.range x ∪
   permDiagSet x` over all computable permutations need not admit any computable enumeration
   (`Computable₂ e`): for `x = paritySampleMatrix`, `permDiagSet x` contains every computable
   binary sequence with infinitely many `true` and `false` entries, so diagonalization refutes any
   computable enumeration of `iterDiagSet paritySampleMatrix 0`
   (`not_computable₂_enum_initialUnion_paritySampleMatrix`).
-/

public section

namespace Papers.arxiv_2503_18575

open Cardinal Set

/-! ### Section 6: Computable Sequences `ℛ` and Closure Under Diagonalization -/

/-- The set `ℛ` of all computable infinite binary sequences `ℕ → Bool`. -/
def computableSeqs : Set (ℕ → Bool) :=
  {f : ℕ → Bool | Computable f}

lemma computableSeqs_def :
    computableSeqs = {f : ℕ → Bool | Computable f} := by
  rfl

@[simp]
lemma mem_computableSeqs_iff (f : ℕ → Bool) :
    f ∈ computableSeqs ↔ Computable f :=
  Iff.rfl

private lemma computable_bool_not : Computable (fun b : Bool ↦ !b) :=
  Primrec.not.to_comp

/-- If `x : ℕ → (ℕ → Bool)` is a computable two-variable table (`Computable₂ x`), then its
classical Cantor diagonal `cantorDiag x` is computable. -/
theorem computable_cantorDiag {x : ℕ → (ℕ → Bool)} (hx : Computable₂ x) :
    Computable (cantorDiag x) := by
  have hdiag : (fun i : ℕ ↦ x i i) = (fun p : ℕ × ℕ ↦ x p.1 p.2) ∘ (fun i : ℕ ↦ (i, i)) :=
    rfl
  have hcomp : Computable (fun i : ℕ ↦ x i i) := by
    rw [hdiag]
    exact Computable.comp (f := fun p : ℕ × ℕ ↦ x p.1 p.2) (g := fun i : ℕ ↦ (i, i))
      hx (Computable.pair Computable.id Computable.id)
  have heq : cantorDiag x = fun i : ℕ ↦ !(x i i) := cantorDiag_def x
  rw [heq]
  exact computable_bool_not.comp hcomp

/-- Under `Computable₂ x`, `cantorDiag x` belongs to `computableSeqs`. -/
theorem cantorDiag_mem_computableSeqs {x : ℕ → (ℕ → Bool)} (hx : Computable₂ x) :
    cantorDiag x ∈ computableSeqs :=
  computable_cantorDiag hx

/-- Under `Computable₂ x`, for every computable permutation `π : ComputablePerm`, the permuted
diagonal sequence `permDiag x π.toPerm` is computable. -/
theorem computable_permDiag {x : ℕ → (ℕ → Bool)} (hx : Computable₂ x) (π : ComputablePerm) :
    Computable (permDiag x π.toPerm) := by
  have hcomp : Computable (fun i : ℕ ↦ x i (π.toPerm i)) :=
    Computable.comp (f := fun p : ℕ × ℕ ↦ x p.1 p.2) (g := fun i : ℕ ↦ (i, π.toPerm i))
      hx (Computable.pair Computable.id π.computable)
  have heq : permDiag x π.toPerm = fun i : ℕ ↦ !(x i (π.toPerm i)) := permDiag_def x π.toPerm
  rw [heq]
  exact computable_bool_not.comp hcomp

/-- Under `Computable₂ x`, every element of `permDiagSet x` (`Y`) is computable. -/
theorem permDiagSet_subset_computableSeqs {x : ℕ → (ℕ → Bool)} (hx : Computable₂ x) :
    permDiagSet x ⊆ computableSeqs := by
  intro y hy
  rw [mem_permDiagSet_iff] at hy
  rcases hy with ⟨π, rfl⟩
  exact computable_permDiag hx π

/-- Under `Computable₂ x`, the union `Set.range x ∪ permDiagSet x` (`X₁ = X ∪ Y`) is contained in
`computableSeqs`. -/
theorem initialUnion_subset_computableSeqs {x : ℕ → (ℕ → Bool)} (hx : Computable₂ x) :
    Set.range x ∪ permDiagSet x ⊆ computableSeqs := by
  refine Set.union_subset ?_ (permDiagSet_subset_computableSeqs hx)
  rintro _ ⟨i, rfl⟩
  exact Computable.comp (f := fun p : ℕ × ℕ ↦ x p.1 p.2) (g := fun j : ℕ ↦ (i, j))
    hx (Computable.pair (Computable.const i) Computable.id)

/-! ### Effective Stage-by-Stage Diagonal Enumeration -/

/-- Effective stage-by-stage diagonalization of an enumeration `e₀ : ℕ → (ℕ → Bool)`: stage `0` is
`e₀`, and stage `n + 1` prepends `cantorDiag (effDiagEnum e₀ n)` at index `0` while shifting
earlier entries by one. -/
def effDiagEnum (e₀ : ℕ → (ℕ → Bool)) : ℕ → (ℕ → (ℕ → Bool))
  | 0 => e₀
  | n + 1 => fun k ↦ Nat.casesOn k (cantorDiag (effDiagEnum e₀ n)) (effDiagEnum e₀ n)

@[simp]
theorem effDiagEnum_zero (e₀ : ℕ → (ℕ → Bool)) :
    effDiagEnum e₀ 0 = e₀ := by
  rfl

@[simp]
theorem effDiagEnum_succ_zero (e₀ : ℕ → (ℕ → Bool)) (n : ℕ) :
    effDiagEnum e₀ (n + 1) 0 = cantorDiag (effDiagEnum e₀ n) := by
  rfl

@[simp]
theorem effDiagEnum_succ_succ (e₀ : ℕ → (ℕ → Bool)) (n k : ℕ) :
    effDiagEnum e₀ (n + 1) (k + 1) = effDiagEnum e₀ n k := by
  rfl

private lemma computable₂_prepend {d : ℕ → Bool} {e : ℕ → (ℕ → Bool)}
    (hd : Computable d) (he : Computable₂ e) :
    Computable₂ (fun k i ↦ Nat.casesOn (motive := fun _ ↦ Bool) k (d i) (fun m ↦ e m i)) := by
  have hcomp : Computable (fun p : ℕ × ℕ ↦
      Nat.casesOn (motive := fun _ ↦ Bool) p.1 (d p.2) (fun m ↦ e m p.2)) := by
    refine Computable.nat_casesOn Computable.fst (hd.comp Computable.snd) ?_
    exact Computable.comp (f := fun p : ℕ × ℕ ↦ e p.1 p.2)
      (g := fun q : (ℕ × ℕ) × ℕ ↦ (q.2, q.1.2))
      he (Computable.pair Computable.snd (Computable.snd.comp Computable.fst))
  exact hcomp

/-- If the initial enumeration `e₀` is computable (`Computable₂ e₀`), then every stage
`effDiagEnum e₀ n` is a computable enumeration (`Computable₂ (effDiagEnum e₀ n)`). -/
theorem computable₂_effDiagEnum {e₀ : ℕ → (ℕ → Bool)} (he₀ : Computable₂ e₀) :
    ∀ n : ℕ, Computable₂ (effDiagEnum e₀ n)
  | 0 => he₀
  | n + 1 => by
    have hprev := computable₂_effDiagEnum he₀ n
    have hprep := computable₂_prepend (computable_cantorDiag hprev) hprev
    have heq : effDiagEnum e₀ (n + 1) = fun k i ↦
        Nat.casesOn (motive := fun _ ↦ Bool) k
          (cantorDiag (effDiagEnum e₀ n) i) (fun m ↦ effDiagEnum e₀ n m i) := by
      funext k i
      cases k <;> simp
    rw [heq]
    exact hprep

/-- The ranges `Set.range (effDiagEnum e₀ n)` form a strictly increasing chain of sets. -/
theorem effDiagSet_strictMono (e₀ : ℕ → (ℕ → Bool)) :
    StrictMono (fun n ↦ Set.range (effDiagEnum e₀ n)) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hrange : Set.range (effDiagEnum e₀ (n + 1)) =
      insert (cantorDiag (effDiagEnum e₀ n)) (Set.range (effDiagEnum e₀ n)) := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      cases k with
      | zero => exact Set.mem_insert _ _
      | succ m => exact Set.mem_insert_of_mem _ ⟨m, rfl⟩
    · rintro (rfl | ⟨m, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨m + 1, rfl⟩
  rw [hrange]
  exact Set.ssubset_insert (cantorDiag_not_mem_range (effDiagEnum e₀ n))

/-- The effective limit set `⋃ n, Set.range (effDiagEnum e₀ n)` generated by iterating effective
diagonalization from `e₀`. -/
def effDiagLimitSet (e₀ : ℕ → (ℕ → Bool)) : Set (ℕ → Bool) :=
  ⋃ n : ℕ, Set.range (effDiagEnum e₀ n)

private lemma effDiagEnum_eval_eq (e₀ : ℕ → (ℕ → Bool)) (n k i : ℕ) :
    effDiagEnum e₀ n k i =
      if k < n then !(effDiagEnum e₀ (n - 1 - k) i i)
      else e₀ (k - n) i := by
  induction n generalizing k with
  | zero =>
      simp [effDiagEnum_zero]
  | succ m ih =>
      cases k with
      | zero =>
          simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_zero,
            effDiagEnum_succ_zero, cantorDiag_apply]
      | succ k' =>
          by_cases hk : k' < m
          · have hk1 : k' + 1 < m + 1 := Nat.succ_lt_succ hk
            have hsub : m + 1 - 1 - (k' + 1) = m - 1 - k' := by omega
            simp only [effDiagEnum_succ_succ, hk1, ↓reduceIte, hsub]
            simpa [hk] using ih k'
          · have hk1 : ¬ (k' + 1 < m + 1) := by omega
            have hsub : k' + 1 - (m + 1) = k' - m := by omega
            simp only [effDiagEnum_succ_succ, hk1, ↓reduceIte, hsub]
            simpa [hk] using ih k'

private lemma computable₂_effDiagDiag {e₀ : ℕ → (ℕ → Bool)} (he₀ : Computable₂ e₀) :
    Computable₂ (fun i n ↦ effDiagEnum e₀ n i i) := by
  let g : ℕ → List Bool → Option Bool := fun i l ↦
    if l.length ≤ i then
      Option.some (e₀ (i - l.length) i)
    else
      (l[l.length - 1 - i]?).map (fun b ↦ !b)
  have hg : Computable₂ g := by
    have hlen : Computable (fun p : ℕ × List Bool ↦ p.2.length) :=
      Computable.list_length.comp Computable.snd
    have hcond : Computable (fun p : ℕ × List Bool ↦ decide (p.2.length ≤ p.1)) :=
      Computable.comp (f := fun q : ℕ × ℕ ↦ decide (q.1 ≤ q.2))
        (g := fun p : ℕ × List Bool ↦ (p.2.length, p.1))
        Primrec.nat_le.decide.to_comp (Computable.pair hlen Computable.fst)
    have hbase : Computable (fun p : ℕ × List Bool ↦ Option.some (e₀ (p.1 - p.2.length) p.1)) :=
      Computable.option_some.comp (Computable.comp
        (f := fun q : ℕ × ℕ ↦ e₀ q.1 q.2)
        (g := fun p : ℕ × List Bool ↦ (p.1 - p.2.length, p.1))
        he₀
        (Computable.pair
          ((Primrec.nat_sub.comp Primrec.fst
            (Primrec.list_length.comp Primrec.snd)).to_comp)
          Computable.fst))
    have hidx : Computable (fun p : ℕ × List Bool ↦ p.2.length - 1 - p.1) := by
      have hp : Primrec (fun n : ℕ × ℕ ↦ n.1 - 1 - n.2) :=
        Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)) Primrec.snd
      exact hp.to_comp.comp (Computable.pair hlen Computable.fst)
    have hget : Computable (fun p : ℕ × List Bool ↦ p.2[p.2.length - 1 - p.1]?) :=
      Computable.list_getElem?.comp Computable.snd hidx
    have hrec : Computable (fun p : ℕ × List Bool ↦
        (p.2[p.2.length - 1 - p.1]?).map (fun b ↦ !b)) :=
      Computable.option_map hget (computable_bool_not.comp Computable.snd)
    refine (Computable.cond hcond hbase hrec).of_eq fun p ↦ ?_
    by_cases hle : p.2.length ≤ p.1 <;> simp [g, hle]
  refine Computable.nat_strong_rec (fun i n ↦ effDiagEnum e₀ n i i) hg fun i n ↦ ?_
  have hlen : ((List.range n).map (fun m ↦ effDiagEnum e₀ m i i)).length = n := by simp
  by_cases hle : n ≤ i
  · have hlt : ¬ i < n := Nat.not_lt.mpr hle
    have hev := effDiagEnum_eval_eq e₀ n i i
    simp [g, hlen, hle, hlt, hev]
  · have hlt : i < n := Nat.lt_of_not_ge hle
    have hsub : n - 1 - i < n := by omega
    have hev := effDiagEnum_eval_eq e₀ n i i
    simp [g, hlen, hle, hlt, hsub, hev]

/-- When `e₀` is a computable enumeration (`Computable₂ e₀`), the limit union `effDiagLimitSet e₀`
is itself computably enumerable (`∃ E, Computable₂ E ∧ Set.range E = effDiagLimitSet e₀`). -/
theorem exists_computable₂_enum_effDiagLimitSet {e₀ : ℕ → (ℕ → Bool)} (he₀ : Computable₂ e₀) :
    ∃ E : ℕ → (ℕ → Bool), Computable₂ E ∧ Set.range E = effDiagLimitSet e₀ := by
  let E : ℕ → (ℕ → Bool) := fun m i ↦ effDiagEnum e₀ m.unpair.1 m.unpair.2 i
  refine ⟨E, ?_, ?_⟩
  · have hdiag := computable₂_effDiagDiag he₀
    have hn : Computable (fun p : ℕ × ℕ ↦ p.1.unpair.1) :=
      Computable.fst.comp (Computable.unpair.comp Computable.fst)
    have hk : Computable (fun p : ℕ × ℕ ↦ p.1.unpair.2) :=
      Computable.snd.comp (Computable.unpair.comp Computable.fst)
    have hcond : Computable (fun p : ℕ × ℕ ↦ decide (p.1.unpair.2 < p.1.unpair.1)) :=
      Computable.comp (f := fun q : ℕ × ℕ ↦ decide (q.1 < q.2))
        (g := fun p : ℕ × ℕ ↦ (p.1.unpair.2, p.1.unpair.1))
        Primrec.nat_lt.decide.to_comp (Computable.pair hk hn)
    have hltBranch : Computable (fun p : ℕ × ℕ ↦
        !(effDiagEnum e₀ (p.1.unpair.1 - 1 - p.1.unpair.2) p.2 p.2)) := by
      have hstage : Computable (fun p : ℕ × ℕ ↦ p.1.unpair.1 - 1 - p.1.unpair.2) :=
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))
          Primrec.snd).to_comp.comp (Computable.pair hn hk)
      exact computable_bool_not.comp
        (Computable.comp (f := fun q : ℕ × ℕ ↦ effDiagEnum e₀ q.2 q.1 q.1)
          (g := fun p : ℕ × ℕ ↦ (p.2, p.1.unpair.1 - 1 - p.1.unpair.2))
          hdiag (Computable.pair Computable.snd hstage))
    have hgeBranch : Computable (fun p : ℕ × ℕ ↦ e₀ (p.1.unpair.2 - p.1.unpair.1) p.2) := by
      have hdiff : Computable (fun p : ℕ × ℕ ↦ p.1.unpair.2 - p.1.unpair.1) :=
        Computable.comp (f := fun q : ℕ × ℕ ↦ q.1 - q.2)
          (g := fun p : ℕ × ℕ ↦ (p.1.unpair.2, p.1.unpair.1))
          Primrec.nat_sub.to_comp (Computable.pair hk hn)
      exact Computable.comp (f := fun q : ℕ × ℕ ↦ e₀ q.1 q.2)
        (g := fun p : ℕ × ℕ ↦ (p.1.unpair.2 - p.1.unpair.1, p.2))
        he₀ (Computable.pair hdiff Computable.snd)
    refine (Computable.cond hcond hltBranch hgeBranch).of_eq fun p ↦ ?_
    have hev := effDiagEnum_eval_eq e₀ p.1.unpair.1 p.1.unpair.2 p.2
    by_cases h : p.1.unpair.2 < p.1.unpair.1 <;> simp [E, h, hev]
  · ext y
    constructor
    · rintro ⟨m, rfl⟩
      exact Set.mem_iUnion.mpr ⟨m.unpair.1, ⟨m.unpair.2, rfl⟩⟩
    · rintro ⟨_, ⟨n, rfl⟩, ⟨k, rfl⟩⟩
      refine ⟨Nat.pair n k, ?_⟩
      simp [E]

/-- Every sequence in `effDiagLimitSet e₀` is computable whenever `Computable₂ e₀`. -/
theorem effDiagLimitSet_subset_computableSeqs {e₀ : ℕ → (ℕ → Bool)} (he₀ : Computable₂ e₀) :
    effDiagLimitSet e₀ ⊆ computableSeqs := by
  rintro _ ⟨_, ⟨n, rfl⟩, ⟨k, rfl⟩⟩
  have hstage := computable₂_effDiagEnum he₀ n
  exact Computable.comp (f := fun p : ℕ × ℕ ↦ effDiagEnum e₀ n p.1 p.2)
    (g := fun i : ℕ ↦ (k, i))
    hstage (Computable.pair (Computable.const k) Computable.id)

/-- The effective limit set `effDiagLimitSet e₀` is countable. -/
theorem effDiagLimitSet_countable (e₀ : ℕ → (ℕ → Bool)) :
    (effDiagLimitSet e₀).Countable :=
  Set.countable_iUnion (fun n ↦ Set.countable_range (effDiagEnum e₀ n))

/-- The effective limit set `effDiagLimitSet e₀` has cardinality `ℵ₀`. -/
theorem cardinal_effDiagLimitSet (e₀ : ℕ → (ℕ → Bool)) :
    Cardinal.mk (effDiagLimitSet e₀) = ℵ₀ := by
  have hinf : (effDiagLimitSet e₀).Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n ↦ cantorDiag (effDiagEnum e₀ n)) ?_ ?_
    · intro m n hmn
      dsimp only at hmn
      by_contra hne
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · have hmem : cantorDiag (effDiagEnum e₀ m) ∈ Set.range (effDiagEnum e₀ n) := by
          have hsub : Set.range (effDiagEnum e₀ (m + 1)) ⊆ Set.range (effDiagEnum e₀ n) :=
            (effDiagSet_strictMono e₀).monotone (Nat.succ_le_of_lt hlt)
          exact hsub ⟨0, effDiagEnum_succ_zero e₀ m⟩
        rw [hmn] at hmem
        exact cantorDiag_not_mem_range (effDiagEnum e₀ n) hmem
      · exact hne rfl
      · have hmem : cantorDiag (effDiagEnum e₀ n) ∈ Set.range (effDiagEnum e₀ m) := by
          have hsub : Set.range (effDiagEnum e₀ (n + 1)) ⊆ Set.range (effDiagEnum e₀ m) :=
            (effDiagSet_strictMono e₀).monotone (Nat.succ_le_of_lt hgt)
          exact hsub ⟨0, effDiagEnum_succ_zero e₀ n⟩
        rw [← hmn] at hmem
        exact cantorDiag_not_mem_range (effDiagEnum e₀ m) hmem
    · intro n
      exact Set.mem_iUnion.mpr ⟨n + 1, ⟨0, effDiagEnum_succ_zero e₀ n⟩⟩
  have : Infinite (effDiagLimitSet e₀) := hinf.to_subtype
  have : Countable (effDiagLimitSet e₀) := (effDiagLimitSet_countable e₀).to_subtype
  exact Cardinal.mk_eq_aleph0 (effDiagLimitSet e₀)

/-! ### Countability of `ℛ` and Continuum Abundance of Non-Computable Sequences -/

private lemma computable_bool_toNat : Computable (fun b : Bool ↦ if b then (1 : ℕ) else 0) := by
  have hp : Primrec (fun b : Bool ↦ if b then (1 : ℕ) else 0) :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b ↦ by
      cases b <;> rfl
  exact hp.to_comp

/-- The set `computableSeqs` (`ℛ`) of all computable binary sequences is countable. -/
theorem countable_computableSeqs :
    computableSeqs.Countable := by
  have hinj : Function.Injective (fun f : computableSeqs ↦
      (⟨fun n ↦ if f.1 n then (1 : ℕ) else 0, computable_bool_toNat.comp f.2⟩ :
        {g : ℕ → ℕ // Computable g})) := by
    intro f g hfg
    have hval : (fun n ↦ if f.1 n then (1 : ℕ) else 0) =
        (fun n ↦ if g.1 n then (1 : ℕ) else 0) := congrArg Subtype.val hfg
    apply Subtype.ext
    funext n
    have hn := congrFun hval n
    cases hf : f.1 n <;> cases hg : g.1 n <;> simp [hf, hg] at hn ⊢
  have : Countable computableSeqs := Function.Injective.countable hinj
  exact Set.to_countable computableSeqs

/-- The set `computableSeqs` (`ℛ`) has cardinality `ℵ₀`. -/
theorem cardinal_computableSeqs :
    Cardinal.mk computableSeqs = ℵ₀ := by
  have hsub : effDiagLimitSet (fun _ _ ↦ false) ⊆ computableSeqs :=
    effDiagLimitSet_subset_computableSeqs (Computable.to₂ (Computable.const false))
  have hinf : computableSeqs.Infinite :=
    (Set.infinite_coe_iff.mp (by
      rw [← Cardinal.aleph0_le_mk_iff, cardinal_effDiagLimitSet])).mono hsub
  have : Infinite computableSeqs := hinf.to_subtype
  have : Countable computableSeqs := countable_computableSeqs.to_subtype
  exact Cardinal.mk_eq_aleph0 computableSeqs

/-- `computableSeqs` (`ℛ`) is a proper subset of `ℕ → Bool`. -/
theorem computableSeqs_ssubset_univ :
    computableSeqs ⊂ Set.univ := by
  refine ⟨Set.subset_univ _, fun huniv ↦ ?_⟩
  have heq : computableSeqs = Set.univ := Set.univ_subset_iff.mp huniv
  have hmk : Cardinal.mk computableSeqs = Cardinal.mk (ℕ → Bool) := by
    rw [heq, Cardinal.mk_univ]
  rw [cardinal_computableSeqs, cardinal_cantorSpace_eq_continuum] at hmk
  exact (ne_of_lt Cardinal.aleph0_lt_continuum) hmk

/-- There exists a non-computable infinite binary sequence `f : ℕ → Bool`. -/
theorem exists_noncomputable_seq :
    ∃ f : ℕ → Bool, ¬ Computable f :=
  exists_not_mem_of_countable countable_computableSeqs

/-- The set `Set.univ \ computableSeqs` of non-computable binary sequences has continuum
cardinality `𝔠` (`2 ^ ℵ₀`). -/
theorem cardinal_noncomputableSeqs :
    Cardinal.mk ↥(Set.univ \ computableSeqs) = 𝔠 := by
  have hsum : Cardinal.mk computableSeqs + Cardinal.mk ↥(Set.univ \ computableSeqs) =
      Cardinal.mk (ℕ → Bool) := by
    have h := Cardinal.mk_sum_compl computableSeqs
    simpa [Set.compl_eq_univ_sdiff] using h
  rw [cardinal_computableSeqs, cardinal_cantorSpace_eq_continuum] at hsum
  refine le_antisymm ?_ ?_
  · calc
      Cardinal.mk ↥(Set.univ \ computableSeqs) ≤ Cardinal.mk (ℕ → Bool) :=
        Cardinal.mk_set_le _
      _ = 𝔠 := cardinal_cantorSpace_eq_continuum
  · by_contra hlt
    push Not at hlt
    have hle : ℵ₀ + Cardinal.mk ↥(Set.univ \ computableSeqs) < 𝔠 :=
      Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum Cardinal.aleph0_lt_continuum hlt
    rw [hsum] at hle
    exact lt_irrefl 𝔠 hle

/-! ### Counterexamples for Section 4/6 Scoping -/

/-- Counterexample showing that without `Computable₂ x`, even if `Set.range x ⊆ computableSeqs`,
`limitDiagSet x ⊆ computableSeqs` fails: enumerating all of `computableSeqs` puts
`setDiag (iterDiagSet x 0)` outside `computableSeqs`. -/
theorem exists_range_subset_computableSeqs_limitDiagSet_not_subset :
    ∃ x : ℕ → (ℕ → Bool),
      Set.range x ⊆ computableSeqs ∧ ¬ (limitDiagSet x ⊆ computableSeqs) := by
  have hne : computableSeqs.Nonempty := ⟨fun _ ↦ false, Computable.const false⟩
  obtain ⟨x, hx⟩ := countable_computableSeqs.exists_eq_range hne
  refine ⟨x, by rw [← hx], fun hsub ↦ ?_⟩
  have hmem1 : setDiag (iterDiagSet x 0) ∈ limitDiagSet x := by
    rw [limitDiagSet_def]
    refine Set.mem_iUnion.mpr ⟨1, ?_⟩
    rw [iterDiagSet_succ]
    exact Set.mem_insert _ _
  have hcomp : setDiag (iterDiagSet x 0) ∈ Set.range x := by
    rw [← hx]
    exact hsub hmem1
  have hsub0 : Set.range x ⊆ iterDiagSet x 0 := by
    rw [iterDiagSet_zero]
    exact Set.subset_union_left
  exact setDiag_not_mem (iterDiagSet_countable x 0) (hsub0 hcomp)

private def countTrueBefore (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countTrueBefore s n + if s n then 1 else 0

private def countFalseBefore (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countFalseBefore s n + if s n then 0 else 1

private lemma countTrueBefore_mono (s : ℕ → Bool) : Monotone (countTrueBefore s) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  simp [countTrueBefore]

private lemma countFalseBefore_mono (s : ℕ → Bool) : Monotone (countFalseBefore s) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  simp [countFalseBefore]

private lemma computable_countTrueBefore {s : ℕ → Bool} (hs : Computable s) :
    Computable (countTrueBefore s) := by
  have hacc : Computable (fun q : ℕ × (ℕ × ℕ) ↦ q.2.2) :=
    Computable.snd.comp Computable.snd
  have hbit : Computable (fun q : ℕ × (ℕ × ℕ) ↦ if s q.2.1 then (1 : ℕ) else 0) :=
    computable_bool_toNat.comp (hs.comp (Computable.fst.comp Computable.snd))
  have hstep : Computable (fun q : ℕ × (ℕ × ℕ) ↦ q.2.2 + if s q.2.1 then (1 : ℕ) else 0) :=
    Computable.comp (f := fun p : ℕ × ℕ ↦ p.1 + p.2)
      (g := fun q : ℕ × (ℕ × ℕ) ↦ (q.2.2, if s q.2.1 then (1 : ℕ) else 0))
      Primrec.nat_add.to_comp (Computable.pair hacc hbit)
  have hrec := Computable.nat_rec Computable.id (Computable.const 0) (Computable.to₂ hstep)
  refine hrec.of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [countTrueBefore, ← ih]
      rfl

private lemma computable_countFalseBefore {s : ℕ → Bool} (hs : Computable s) :
    Computable (countFalseBefore s) := by
  have hto : Computable (fun b : Bool ↦ if b then (0 : ℕ) else 1) :=
    (computable_bool_toNat.comp computable_bool_not).of_eq fun b ↦ by cases b <;> rfl
  have hacc : Computable (fun q : ℕ × (ℕ × ℕ) ↦ q.2.2) :=
    Computable.snd.comp Computable.snd
  have hbit : Computable (fun q : ℕ × (ℕ × ℕ) ↦ if s q.2.1 then (0 : ℕ) else 1) :=
    hto.comp (hs.comp (Computable.fst.comp Computable.snd))
  have hstep : Computable (fun q : ℕ × (ℕ × ℕ) ↦ q.2.2 + if s q.2.1 then (0 : ℕ) else 1) :=
    Computable.comp (f := fun p : ℕ × ℕ ↦ p.1 + p.2)
      (g := fun q : ℕ × (ℕ × ℕ) ↦ (q.2.2, if s q.2.1 then (0 : ℕ) else 1))
      Primrec.nat_add.to_comp (Computable.pair hacc hbit)
  have hrec := Computable.nat_rec Computable.id (Computable.const 0) (Computable.to₂ hstep)
  refine hrec.of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [countFalseBefore, ← ih]
      rfl

/-- Counterexample showing that even for a computable matrix `x = paritySampleMatrix`,
`iterDiagSet paritySampleMatrix 0` (`X₁ = X ∪ Y`) admits no computable enumeration `Computable₂ e`:
`permDiagSet paritySampleMatrix` already contains every computable sequence with infinitely many
`true` and `false` entries. -/
theorem not_computable₂_enum_initialUnion_paritySampleMatrix :
    ¬ ∃ e : ℕ → (ℕ → Bool), Computable₂ e ∧ Set.range e = iterDiagSet paritySampleMatrix 0 := by
  rintro ⟨e, he, hrange⟩
  let g : ℕ → Bool := fun n ↦
    if n % 3 = 0 then !(e (n / 3) n)
    else if n % 3 = 1 then true
    else false
  have hg_comp : Computable g := by
    have hdiv3 : Computable (fun n : ℕ ↦ n / 3) :=
      (Primrec.nat_div.comp Primrec.id (Primrec.const 3)).to_comp
    have hdiag : Computable (fun n : ℕ ↦ e (n / 3) n) :=
      Computable.comp (f := fun p : ℕ × ℕ ↦ e p.1 p.2) (g := fun n : ℕ ↦ (n / 3, n))
        he (Computable.pair hdiv3 Computable.id)
    have hm1 : Computable (fun n : ℕ ↦ decide (n % 3 = 0)) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 3))
        (Primrec.const 0)).decide.to_comp
    have hm2 : Computable (fun n : ℕ ↦ decide (n % 3 = 1)) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 3))
        (Primrec.const 1)).decide.to_comp
    refine (Computable.cond hm1 (computable_bool_not.comp hdiag)
      (Computable.cond hm2 (Computable.const true) (Computable.const false))).of_eq fun n ↦ ?_
    simp only [g]
    split_ifs <;> simp_all
  have hg_perm : g ∈ permDiagSet paritySampleMatrix := by
    let f : ℕ → ℕ := fun n ↦
      if g n then 2 * countTrueBefore g n else 2 * countFalseBefore g n + 1
    have hf_comp : Computable f := by
      have ht := computable_countTrueBefore hg_comp
      have hf := computable_countFalseBefore hg_comp
      have h2t : Computable (fun n : ℕ ↦ 2 * countTrueBefore g n) :=
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp.comp ht
      have h2f : Computable (fun n : ℕ ↦ 2 * countFalseBefore g n + 1) :=
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
          (Primrec.const 1)).to_comp.comp hf
      exact (Computable.cond hg_comp h2t h2f).of_eq fun n ↦ by
        cases hgn : g n <;> simp [f, hgn]
    have hf_inj : Function.Injective f := by
      have haux : ∀ a b : ℕ, a < b → f a ≠ f b := by
        intro a b hlt hab
        cases ha : g a <;> cases hb : g b
        · have hle : countFalseBefore g a + 1 ≤ countFalseBefore g b := by
            have h1 : countFalseBefore g (a + 1) = countFalseBefore g a + 1 := by
              simp [countFalseBefore, ha]
            exact h1 ▸ countFalseBefore_mono g hlt
          simp [f, ha, hb] at hab
          omega
        · simp [f, ha, hb] at hab
          omega
        · simp [f, ha, hb] at hab
          omega
        · have hle : countTrueBefore g a + 1 ≤ countTrueBefore g b := by
            have h1 : countTrueBefore g (a + 1) = countTrueBefore g a + 1 := by
              simp [countTrueBefore, ha]
            exact h1 ▸ countTrueBefore_mono g hlt
          simp [f, ha, hb] at hab
          omega
      intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact False.elim (haux a b hlt hab)
      · rfl
      · exact False.elim (haux b a hgt hab.symm)
    have hf_surj : Function.Surjective f := by
      intro m
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hgt : ∀ j : ℕ, j < countTrueBefore g (3 * j + 2) := by
          intro j
          induction j with
          | zero =>
              have h1 : g 1 = true := by simp [g]
              simp [countTrueBefore, h1]
          | succ j ih =>
              have ha : countTrueBefore g (3 * j + 2) ≤ countTrueBefore g (3 * j + 4) :=
                countTrueBefore_mono g (by omega)
              have hb : g (3 * j + 4) = true := by
                have hmod : (3 * j + 4) % 3 = 1 := by omega
                simp [g, hmod]
              have hc : countTrueBefore g (3 * j + 5) = countTrueBefore g (3 * j + 4) + 1 := by
                simp [countTrueBefore, hb]
              have hidx : 3 * (j + 1) + 2 = 3 * j + 5 := by omega
              rw [hidx, hc]
              exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le ih ha)
        let S : ℕ → Prop := fun n ↦ k < countTrueBefore g (n + 1)
        have hSne : ∃ n : ℕ, S n := ⟨3 * k + 1, hgt k⟩
        classical
        let n₀ := Nat.find hSne
        have hn₀ : k < countTrueBefore g (n₀ + 1) := Nat.find_spec hSne
        have hn₀_min : countTrueBefore g n₀ ≤ k := by
          rcases Nat.eq_zero_or_pos n₀ with h0 | hpos
          · rw [h0]; simp [countTrueBefore]
          · obtain ⟨p, hp_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
            have hp_lt : p < n₀ := by omega
            have hp : ¬ k < countTrueBefore g (p + 1) := Nat.find_min hSne hp_lt
            have heq : countTrueBefore g n₀ = countTrueBefore g (p + 1) := congrArg _ hp_eq
            omega
        have hgn : g n₀ = true := by
          by_contra hgf
          have hgf' : g n₀ = false := Bool.eq_false_iff.mpr hgf
          have heq : countTrueBefore g (n₀ + 1) = countTrueBefore g n₀ := by
            simp [countTrueBefore, hgf']
          omega
        have hcnt : countTrueBefore g n₀ = k := by
          have heq : countTrueBefore g (n₀ + 1) = countTrueBefore g n₀ + 1 := by
            simp [countTrueBefore, hgn]
          omega
        refine ⟨n₀, ?_⟩
        simp only [f, hgn, ↓reduceIte, hcnt]
        omega
      · have hgt : ∀ j : ℕ, j < countFalseBefore g (3 * j + 3) := by
          intro j
          induction j with
          | zero =>
              have h2 : g 2 = false := by simp [g]
              simp [countFalseBefore, h2]
          | succ j ih =>
              have ha : countFalseBefore g (3 * j + 3) ≤ countFalseBefore g (3 * j + 5) :=
                countFalseBefore_mono g (by omega)
              have hb : g (3 * j + 5) = false := by
                have hm0 : (3 * j + 5) % 3 = 2 := by omega
                simp [g, hm0]
              have hc : countFalseBefore g (3 * j + 6) = countFalseBefore g (3 * j + 5) + 1 := by
                simp [countFalseBefore, hb]
              have hidx : 3 * (j + 1) + 3 = 3 * j + 6 := by omega
              rw [hidx, hc]
              exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le ih ha)
        let S : ℕ → Prop := fun n ↦ k < countFalseBefore g (n + 1)
        have hSne : ∃ n : ℕ, S n := ⟨3 * k + 2, hgt k⟩
        classical
        let n₀ := Nat.find hSne
        have hn₀ : k < countFalseBefore g (n₀ + 1) := Nat.find_spec hSne
        have hn₀_min : countFalseBefore g n₀ ≤ k := by
          rcases Nat.eq_zero_or_pos n₀ with h0 | hpos
          · rw [h0]; simp [countFalseBefore]
          · obtain ⟨p, hp_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
            have hp_lt : p < n₀ := by omega
            have hp : ¬ k < countFalseBefore g (p + 1) := Nat.find_min hSne hp_lt
            have heq : countFalseBefore g n₀ = countFalseBefore g (p + 1) := congrArg _ hp_eq
            omega
        have hgn : g n₀ = false := by
          by_contra hgt'
          have hgt'' : g n₀ = true := Bool.eq_true_of_not_eq_false hgt'
          have heq : countFalseBefore g (n₀ + 1) = countFalseBefore g n₀ := by
            simp [countFalseBefore, hgt'']
          omega
        have hcnt : countFalseBefore g n₀ = k := by
          have heq : countFalseBefore g (n₀ + 1) = countFalseBefore g n₀ + 1 := by
            simp [countFalseBefore, hgn]
          omega
        refine ⟨n₀, ?_⟩
        simp [f, hgn, hcnt]
    let π : ComputablePerm := ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hf_comp⟩
    rw [mem_permDiagSet_iff]
    refine ⟨π, ?_⟩
    funext n
    have hπ : π.toPerm n = f n := rfl
    cases hgn : g n
    · have hodd : Odd (2 * countFalseBefore g n + 1) := ⟨countFalseBefore g n, rfl⟩
      simp [permDiag_apply, paritySampleMatrix_apply, hπ, f, hgn, hodd]
    · have heven : ¬ Odd (2 * countTrueBefore g n) := by
        rintro ⟨m, hm⟩
        omega
      simp [permDiag_apply, paritySampleMatrix_apply, hπ, f, hgn, heven]
  have hg_mem : g ∈ Set.range e := by
    rw [hrange, iterDiagSet_zero]
    exact Set.mem_union_right _ hg_perm
  rcases hg_mem with ⟨k, hk⟩
  have hk3 := congrFun hk (3 * k)
  have hdiv : (3 * k) / 3 = k := by omega
  have hmod : (3 * k) % 3 = 0 := by omega
  simp [g, hdiv, hmod] at hk3

end Papers.arxiv_2503_18575
