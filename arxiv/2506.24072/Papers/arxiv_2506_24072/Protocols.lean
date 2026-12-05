module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Ramanujam, Vaishnavi Sundararajan, S P
   Suresh, "Protocol insecurity with finitely many sessions and XOR", arXiv:2506.24072,
   https://arxiv.org/abs/2506.24072. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_24072.SubtermProperty

/-!
# Protocols, Sessions, Runs, Attacks, and Honest Sends

This module formalizes Section 2 (`main.tex:463–501`) and the opening definitions and Observation
`obs:honestsends` of Section 3 (`main.tex:503–514`) of R Ramanujam, Vaishnavi Sundararajan, and
S P Suresh, *Protocol insecurity with finitely many sessions and XOR* (`arXiv:2506.24072`).

## Main definitions

* `Papers.arxiv_2506_24072.Role`, `Role.agVars`, `Role.intVars`, `Role.WellFormed`:
  protocol roles and well-formedness (`def:prot`, `main.tex:464–468`).
* `Papers.arxiv_2506_24072.Protocol`, `Protocol.WellFormed`: protocols (`def:prot`).
* `Papers.arxiv_2506_24072.Session`, `Session.Valid`, `Session.Coherent`:
  protocol sessions and coherence (`def:sessions`, `main.tex:470–474`).
* `Papers.arxiv_2506_24072.IsInterleavingPrefix`, `IsRunOfSessions`, `IsKBoundedRun`,
  `IsKBoundedAttack`, `KBoundedInsecurity`: protocol runs, attacks, and the `K`-bounded
  insecurity problem (`def:protruns`, `def:insecurity`, `main.tex:476–501`).
* `Papers.arxiv_2506_24072.constSet`, `stdNonVarSet`: the finite term sets `T_p` and `D`
  (`main.tex:506`).

## Main results

* `Papers.arxiv_2506_24072.obs_honest_sends`: Observation `obs:honestsends`
  (`main.tex:509–514`), proved unconditionally without assuming normalization of `X_i τ_i`.
-/

public section

namespace Papers.arxiv_2506_24072

universe u v w

section Protocols
variable {V : Type u} {N : Type v} {K : Type w}
variable [LinearOrder V] [LinearOrder N] [LinearOrder K]

/-- Predicate characterizing variable terms (`t ∈ V`). -/
@[expose] def Term.IsVar : Term V N K → Prop
  | .var _ => True
  | _ => False

instance instDecidableTermIsVar (t : Term V N K) : Decidable t.IsVar := by
  cases t <;> unfold Term.IsVar <;> infer_instance

section
omit [LinearOrder V] [LinearOrder N] [LinearOrder K]
@[simp] theorem Term.isVar_var (x : V) : (Term.var (N := N) (K := K) x).IsVar := trivial
@[simp] theorem Term.not_isVar_name (m : N) : ¬ (Term.name (V := V) (K := K) m).IsVar :=
  not_false
@[simp] theorem Term.not_isVar_pk (k : K) : ¬ (Term.pk (V := V) (N := N) k).IsVar := not_false
@[simp] theorem Term.not_isVar_pair (u v : Term V N K) : ¬ (Term.pair u v).IsVar := not_false
@[simp] theorem Term.not_isVar_senc (u v : Term V N K) : ¬ (Term.senc u v).IsVar := not_false
@[simp] theorem Term.not_isVar_aenc (u : Term V N K) (k : K) : ¬ (Term.aenc u k).IsVar :=
  not_false
@[simp] theorem Term.not_isVar_xor (ts : List (Term V N K)) : ¬ (Term.xor ts).IsVar := not_false
end

/-- Finite set of all terms appearing as receives or sends in a step sequence. -/
def stepTerms (steps : List (Term V N K × Term V N K)) : Finset (Term V N K) :=
  (steps.flatMap (fun p => [p.1, p.2])).toFinset

theorem mem_stepTerms {steps : List (Term V N K × Term V N K)} {t : Term V N K} :
    t ∈ stepTerms steps ↔ ∃ p ∈ steps, t = p.1 ∨ t = p.2 := by
  simp [stepTerms]

/-- Finite set of received terms `{r₁, …, r_{i+1}}` in the prefix up to 0-based index `i`. -/
def receivesUpTo (steps : List (Term V N K × Term V N K)) (i : ℕ) : Finset (Term V N K) :=
  ((steps.take (i + 1)).map Prod.fst).toFinset

theorem mem_receivesUpTo {steps : List (Term V N K × Term V N K)} {i : ℕ} {t : Term V N K} :
    t ∈ receivesUpTo steps i ↔ ∃ j ≤ i, ∃ hj : j < steps.length, (steps[j]).1 = t := by
  rw [receivesUpTo, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
    have hj_lt : j < steps.length := by rw [List.length_take] at hj; omega
    have hj_le : j ≤ i := by rw [List.length_take] at hj; omega
    exact ⟨j, hj_le, hj_lt, by simp⟩
  · rintro ⟨j, hj_le, hj_lt, rfl⟩
    have hj_take : j < (steps.take (i + 1)).length := by rw [List.length_take]; omega
    exact ⟨(steps.take (i + 1))[j], List.getElem_mem hj_take, by simp⟩

/-- Auxiliary recursion accumulating agent variables (`main.tex:465`) given the variables already
seen in earlier receives. -/
private def agVarsAux (seenRecv : Finset V) : List (Term V N K × Term V N K) → Finset V
  | [] => ∅
  | (r, s) :: rest =>
      let seen' := seenRecv ∪ r.vars
      (s.vars \ seen') ∪ agVarsAux seen' rest

private theorem mem_agVarsAux {seen : Finset V} :
    ∀ (steps : List (Term V N K × Term V N K)) (x : V),
      x ∈ agVarsAux seen steps ↔
        ∃ i : ℕ, ∃ hi : i < steps.length,
          x ∈ (steps[i]).2.vars ∧ x ∉ seen ∧ x ∉ Term.varsSet (receivesUpTo steps i)
  | [], x => by simp [agVarsAux]
  | (r, s) :: rest, x => by
    simp only [agVarsAux, Finset.mem_union, Finset.mem_sdiff, mem_agVarsAux rest x]
    constructor
    · rintro (⟨hxs, hxnot⟩ | ⟨i, hi, hxs, hxnot, hxrec⟩)
      · refine ⟨0, by simp, hxs, fun h => hxnot (Or.inl h), ?_⟩
        rw [Term.mem_varsSet]
        rintro ⟨t, ht, hxt⟩
        rcases mem_receivesUpTo.mp ht with ⟨j, hj0, _, rfl⟩
        have hj : j = 0 := Nat.le_zero.mp hj0
        subst hj
        exact hxnot (Or.inr hxt)
      · refine ⟨i + 1, by simp [hi], hxs, fun h => hxnot (Or.inl h), ?_⟩
        rw [Term.mem_varsSet]
        rintro ⟨t, ht, hxt⟩
        rcases mem_receivesUpTo.mp ht with ⟨j, hji, hjlt, rfl⟩
        cases j with
        | zero => exact hxnot (Or.inr hxt)
        | succ j' =>
          exact hxrec (Term.mem_varsSet.mpr
            ⟨(rest[j']'(by simpa using hjlt)).1,
              mem_receivesUpTo.mpr ⟨j', Nat.le_of_succ_le_succ hji, by simpa using hjlt, rfl⟩,
              hxt⟩)
    · rintro ⟨i, hi, hxs, hxseen, hxrec⟩
      cases i with
      | zero =>
        left
        refine ⟨hxs, ?_⟩
        rintro (h1 | h2)
        · exact hxseen h1
        · exact hxrec (Term.mem_varsSet.mpr
            ⟨r, mem_receivesUpTo.mpr ⟨0, le_rfl, by simp, rfl⟩, h2⟩)
      | succ i' =>
        right
        have hi' : i' < rest.length := by simpa using hi
        refine ⟨i', hi', hxs, ?_, ?_⟩
        · rintro (h1 | h2)
          · exact hxseen h1
          · exact hxrec (Term.mem_varsSet.mpr
              ⟨r, mem_receivesUpTo.mpr ⟨0, Nat.zero_le _, by simp, rfl⟩, h2⟩)
        · intro hmem
          rcases Term.mem_varsSet.mp hmem with ⟨t, ht, hxt⟩
          rcases mem_receivesUpTo.mp ht with ⟨j, hji, hjlt, rfl⟩
          exact hxrec (Term.mem_varsSet.mpr
            ⟨((r, s) :: rest)[j + 1]'(by simpa using hjlt) |>.1,
              mem_receivesUpTo.mpr ⟨j + 1, Nat.succ_le_succ hji, by simpa using hjlt, rfl⟩,
              hxt⟩)

/-- A protocol *role* `R = (X, ρ)` (`def:prot`, `main.tex:465`): initial terms `X` and a finite
sequence `ρ = (r₁, s₁) … (rₙ, sₙ)` of receive/send pairs. -/
@[ext]
structure Role (V : Type u) (N : Type v) (K : Type w) where
  /-- Initial terms `X` known to the honest agent playing this role. -/
  initTerms : Finset (Term V N K)
  /-- Sequence of `(receive, send)` pairs `ρ`. -/
  steps : List (Term V N K × Term V N K)

namespace Role

/-- The set of *agent variables* `agvars(ρ) = ⋃_{i ≤ n} (vars(sᵢ) \ vars({r₁, …, rᵢ}))`
(`main.tex:465`). -/
def agVars (role : Role V N K) : Finset V :=
  agVarsAux ∅ role.steps

/-- Exact indexed characterization of `Role.agVars` matching `main.tex:465`. -/
theorem mem_agVars_iff (role : Role V N K) (x : V) :
    x ∈ role.agVars ↔
      ∃ i : ℕ, ∃ hi : i < role.steps.length,
        x ∈ (role.steps[i]).2.vars ∧ x ∉ Term.varsSet (receivesUpTo role.steps i) := by
  simp [agVars, mem_agVarsAux]

/-- The set of *intruder variables* `intvars(ρ) = vars(ρ) \ agvars(ρ)` (`main.tex:465`). -/
def intVars (role : Role V N K) : Finset V :=
  Term.varsSet (stepTerms role.steps) \ role.agVars

/-- Exact membership characterization of `Role.intVars` (`main.tex:465`). -/
theorem mem_intVars_iff (role : Role V N K) (x : V) :
    x ∈ role.intVars ↔ x ∈ Term.varsSet (stepTerms role.steps) ∧ x ∉ role.agVars := by
  simp [intVars]

theorem agVars_subset_stepVars (role : Role V N K) :
    role.agVars ⊆ Term.varsSet (stepTerms role.steps) := by
  intro x hx
  rcases (mem_agVars_iff role x).mp hx with ⟨i, hi, hxs, _⟩
  exact Term.mem_varsSet.mpr ⟨(role.steps[i]).2,
    mem_stepTerms.mpr ⟨role.steps[i], List.getElem_mem hi, Or.inr rfl⟩, hxs⟩

theorem mem_stepVars_iff_mem_agVars_or_intVars (role : Role V N K) (x : V) :
    x ∈ Term.varsSet (stepTerms role.steps) ↔ x ∈ role.agVars ∨ x ∈ role.intVars := by
  constructor
  · intro hx
    by_cases ha : x ∈ role.agVars
    · exact Or.inl ha
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hx, ha⟩)
  · rintro (ha | hi)
    · exact role.agVars_subset_stepVars ha
    · exact (Finset.mem_sdiff.mp hi).1

/-- Well-formedness of a role (`def:prot`, `main.tex:465`):
1. `X` consists of standard normalized terms;
2. every `rᵢ` and `sᵢ` is normalized;
3. `vars(X) ⊆ agvars(ρ)`;
4. for every step `i`, `X ∪ {r₁, …, rᵢ} ⊢_dy sᵢ`. -/
@[expose] def WellFormed (zero : N) (keyToName : K ↪ N) (role : Role V N K) : Prop :=
  (∀ t ∈ role.initTerms, t.IsStandard ∧ Term.IsNormalized zero t) ∧
  (∀ p ∈ role.steps, Term.IsNormalized zero p.1 ∧ Term.IsNormalized zero p.2) ∧
  Term.varsSet role.initTerms ⊆ role.agVars ∧
  ∀ i (hi : i < role.steps.length),
    Derivation.Derives zero keyToName
      (role.initTerms ∪ receivesUpTo role.steps i) (role.steps[i]).2

end Role

/-- A *protocol* `P = (X₀, {R₁, …, Rₖ})` (`def:prot`, `main.tex:467`). -/
@[ext]
structure Protocol (V : Type u) (N : Type v) (K : Type w) where
  /-- Intruder's initial knowledge `X₀`. -/
  initKnowledge : Finset (Term V N K)
  /-- Finite collection of protocol roles. -/
  roles : List (Role V N K)

namespace Protocol

/-- Well-formedness of a protocol (`def:prot`, `main.tex:467`): `X₀` consists of normalized ground
terms, and every role is well-formed. -/
@[expose] def WellFormed (zero : N) (keyToName : K ↪ N) (prot : Protocol V N K) : Prop :=
  (∀ t ∈ prot.initKnowledge, t.IsGround ∧ Term.IsNormalized zero t) ∧
  ∀ r ∈ prot.roles, r.WellFormed zero keyToName

theorem wellFormed_iff (zero : N) (keyToName : K ↪ N) (prot : Protocol V N K) :
    prot.WellFormed zero keyToName ↔
      (∀ t ∈ prot.initKnowledge, t.IsGround ∧ Term.IsNormalized zero t) ∧
      ∀ r ∈ prot.roles, r.WellFormed zero keyToName := Iff.rfl

end Protocol

/-- A *session* `η = (R, τ)` of a protocol (`def:sessions`, `main.tex:471`). -/
@[ext]
structure Session (V : Type u) (N : Type v) (K : Type w) where
  /-- Underlying role `R = (X, ρ)`. -/
  role : Role V N K
  /-- Honest-agent instantiation substitution `τ`. -/
  honSubst : Subst V N K

namespace Session

/-- Instantiated step sequence `ρτ`. -/
def instSteps (ses : Session V N K) : List (Term V N K × Term V N K) :=
  ses.role.steps.map (fun p => (ses.honSubst.apply p.1, ses.honSubst.apply p.2))

omit [LinearOrder V] [LinearOrder N] [LinearOrder K] in
theorem instSteps_eq (ses : Session V N K) :
    ses.instSteps =
      ses.role.steps.map (fun p => (ses.honSubst.apply p.1, ses.honSubst.apply p.2)) := by
  simp [instSteps]

/-- Instantiated role initial terms `Xτ`. -/
def instInit (ses : Session V N K) : Finset (Term V N K) :=
  ses.honSubst.applySet ses.role.initTerms

theorem mem_instInit {ses : Session V N K} {t : Term V N K} :
    t ∈ ses.instInit ↔ ∃ u ∈ ses.role.initTerms, ses.honSubst.apply u = t :=
  Subst.mem_applySet

/-- Validity of a session of protocol `prot` (`def:sessions`, `main.tex:471`):
`R` is a role of `prot`, `τ(agvars(R)) ⊆ N`, `τ(intvars(R)) ⊆ V`, and `ρτ` consists of normalized
terms only. -/
@[expose] def Valid (zero : N) (prot : Protocol V N K) (ses : Session V N K) : Prop :=
  ses.role ∈ prot.roles ∧
  (∀ x ∈ ses.role.agVars, ∃ a : N, ses.honSubst.toFun x = .name a) ∧
  (∀ x ∈ ses.role.intVars, ∃ y : V, ses.honSubst.toFun x = .var y) ∧
  (∀ p ∈ ses.instSteps, Term.IsNormalized zero p.1 ∧ Term.IsNormalized zero p.2)

/-- Two sessions are *coherent* if `vars(ρ₁τ₁) ∩ vars(ρ₂τ₂) = ∅`
(`def:sessions`, `main.tex:473`). -/
@[expose] def Coherent (s₁ s₂ : Session V N K) : Prop :=
  Disjoint (Term.varsSet (stepTerms s₁.instSteps)) (Term.varsSet (stepTerms s₂.instSteps))

theorem coherent_iff_disjoint (s₁ s₂ : Session V N K) :
    Coherent s₁ s₂ ↔
      Disjoint (Term.varsSet (stepTerms s₁.instSteps)) (Term.varsSet (stepTerms s₂.instSteps)) :=
  Iff.rfl

theorem instInit_isGround {zero : N} {keyToName : K ↪ N} {prot : Protocol V N K}
    {ses : Session V N K} (hprot : prot.WellFormed zero keyToName)
    (hval : ses.Valid zero prot) {t : Term V N K} (ht : t ∈ ses.instInit) : t.IsGround := by
  rcases Subst.mem_applySet.mp ht with ⟨u, hu, rfl⟩
  have hwf := hprot.2 ses.role hval.1
  simp only [Term.isGround_iff_vars_eq_empty, Subst.vars_apply, Finset.eq_empty_iff_forall_notMem]
  intro y hy
  rcases Finset.mem_biUnion.mp hy with ⟨x, hx, hyx⟩
  have hxag : x ∈ ses.role.agVars := hwf.2.2.1 (Term.mem_varsSet.mpr ⟨u, hu, hx⟩)
  rcases hval.2.1 x hxag with ⟨a, ha⟩
  rw [ha, Term.vars_name] at hyx
  exact Finset.notMem_empty y hyx

end Session

/-- `ξ` is a prefix of an interleaving of the step sequences `L : Fin k → List α`
(`def:protruns`, `main.tex:485`), witnessed by a tagged list whose projection onto each session
`i : Fin k` is a prefix of `L i`. -/
@[expose] def IsInterleavingPrefix {k : ℕ} {α : Type*}
    (L : Fin k → List α) (ξ : List α) : Prop :=
  ∃ tag : List (Fin k × α),
    tag.map Prod.snd = ξ ∧
    ∀ i : Fin k, ((tag.filter (fun p => p.1 == i)).map Prod.snd) <+: L i

/-- Intruder knowledge `X_m = X₀ ∪ {s₁, …, s_m}` after `m` steps of `ξ` (`main.tex:488`). -/
def knowledgeAt (X₀ : Finset (Term V N K))
    (ξ : List (Term V N K × Term V N K)) (m : ℕ) : Finset (Term V N K) :=
  X₀ ∪ ((ξ.take m).map Prod.snd).toFinset

theorem mem_knowledgeAt {X₀ : Finset (Term V N K)}
    {ξ : List (Term V N K × Term V N K)} {m : ℕ} {t : Term V N K} :
    t ∈ knowledgeAt X₀ ξ m ↔ t ∈ X₀ ∨ ∃ p ∈ ξ.take m, p.2 = t := by
  simp only [knowledgeAt, Finset.mem_union, List.mem_toFinset, List.mem_map]

theorem knowledgeAt_zero (X₀ : Finset (Term V N K))
    (ξ : List (Term V N K × Term V N K)) : knowledgeAt X₀ ξ 0 = X₀ := by
  simp [knowledgeAt]

theorem knowledgeAt_mono (X₀ : Finset (Term V N K))
    (ξ : List (Term V N K × Term V N K)) {i j : ℕ} (hij : i ≤ j) :
    knowledgeAt X₀ ξ i ⊆ knowledgeAt X₀ ξ j := by
  intro t ht
  simp only [knowledgeAt, Finset.mem_union, List.mem_toFinset, List.mem_map] at ht ⊢
  rcases ht with h0 | ⟨p, hp, rfl⟩
  · exact Or.inl h0
  · right
    refine ⟨p, ?_, rfl⟩
    have hpre : ξ.take i <+: ξ.take j := by
      have : ξ.take i = (ξ.take j).take i := by rw [List.take_take, Nat.min_eq_left hij]
      rw [this]
      exact List.take_prefix i (ξ.take j)
    exact hpre.subset hp

theorem knowledgeAt_succ (X₀ : Finset (Term V N K))
    (ξ : List (Term V N K × Term V N K)) {i : ℕ} (hi : i < ξ.length) :
    knowledgeAt X₀ ξ (i + 1) = insert (ξ[i]).2 (knowledgeAt X₀ ξ i) := by
  ext t
  simp only [knowledgeAt, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_map]
  constructor
  · rintro (h0 | ⟨p, hp, rfl⟩)
    · exact Or.inr (Or.inl h0)
    · rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
      have hj_lt : j < ξ.length := by rw [List.length_take] at hj; omega
      have hj_le : j ≤ i := by rw [List.length_take] at hj; omega
      by_cases hji : j = i
      · subst hji; left; simp
      · right; right
        have hj_i : j < (ξ.take i).length := by rw [List.length_take]; omega
        exact ⟨(ξ.take i)[j], List.getElem_mem hj_i, by simp⟩
  · rintro (rfl | h0 | ⟨p, hp, rfl⟩)
    · right
      have hi_take : i < (ξ.take (i + 1)).length := by rw [List.length_take]; omega
      exact ⟨(ξ.take (i + 1))[i], List.getElem_mem hi_take, by simp⟩
    · exact Or.inl h0
    · right
      rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
      have hj_lt : j < i := by rw [List.length_take] at hj; omega
      have hj_len : j < ξ.length := by rw [List.length_take] at hj; omega
      have hj_succ : j < (ξ.take (i + 1)).length := by rw [List.length_take]; omega
      exact ⟨(ξ.take (i + 1))[j], List.getElem_mem hj_succ, by simp⟩

/-- A pair `(ξ, σ)` belongs to `runs(S)` for a family of `k` pairwise coherent valid sessions
(`def:protruns`, `main.tex:476–494`). -/
@[expose] def IsRunOfSessions {k : ℕ} (zero : N) (keyToName : K ↪ N)
    (prot : Protocol V N K) (sessions : Fin k → Session V N K)
    (ξ : List (Term V N K × Term V N K)) (σ : Subst V N K) : Prop :=
  (∀ i : Fin k, (sessions i).Valid zero prot) ∧
  (∀ i j : Fin k, i ≠ j → Session.Coherent (sessions i) (sessions j)) ∧
  IsInterleavingPrefix (fun i => (sessions i).instSteps) ξ ∧
  σ.IsNormalized zero ∧
  σ.IsGround ∧
  σ.dom = Term.varsSet (stepTerms ξ) ∧
  ∀ i (hi : i < ξ.length),
    Derivation.Derives zero keyToName
      (σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ i))
      (Term.nf zero (σ.apply (ξ[i]).1))

/-- `(ξ, σ)` is a `k`-bounded run of `prot` (`def:protruns`, `main.tex:493`). -/
@[expose] def IsKBoundedRun (k : ℕ) (zero : N) (keyToName : K ↪ N)
    (prot : Protocol V N K) (ξ : List (Term V N K × Term V N K)) (σ : Subst V N K) : Prop :=
  ∃ sessions : Fin k → Session V N K, IsRunOfSessions zero keyToName prot sessions ξ σ

/-- `(ξ, σ)` is an attack with respect to `sessions` and `secret`
(`def:protruns`, `main.tex:495`). -/
@[expose] def IsAttackOfSessions {k : ℕ} (zero : N) (keyToName : K ↪ N) (secret : N)
    (prot : Protocol V N K) (sessions : Fin k → Session V N K)
    (ξ : List (Term V N K × Term V N K)) (σ : Subst V N K) : Prop :=
  IsRunOfSessions zero keyToName prot sessions ξ σ ∧
  Derivation.Derives zero keyToName
    (σ.nfApplySet zero (knowledgeAt prot.initKnowledge ξ ξ.length))
    (.name secret)

/-- `(ξ, σ)` is a `k`-bounded attack of `prot` (`def:protruns`, `main.tex:495`). -/
@[expose] def IsKBoundedAttack (k : ℕ) (zero : N) (keyToName : K ↪ N) (secret : N)
    (prot : Protocol V N K) (ξ : List (Term V N K × Term V N K)) (σ : Subst V N K) : Prop :=
  ∃ sessions : Fin k → Session V N K,
    IsAttackOfSessions zero keyToName secret prot sessions ξ σ

/-- The `k`-bounded insecurity problem (`def:insecurity`, `main.tex:498–500`). -/
@[expose] def KBoundedInsecurity (k : ℕ) (zero : N) (keyToName : K ↪ N) (secret : N)
    (prot : Protocol V N K) : Prop :=
  ∃ ξ σ, IsKBoundedAttack k zero keyToName secret prot ξ σ

/-! ### Section 3 sets `T_p` (`constSet`) and `D` (`stdNonVarSet`) (`main.tex:506`) -/

/-- The finite subterm-closed set
`T_p = st(X₀ ∪ (⋃_{i < k} Xᵢτᵢ) ∪ {r₁, s₁, …, rₙ, sₙ, secret})` (`main.tex:506`). -/
def constSet {k : ℕ} (keyToName : K ↪ N) (secret : N)
    (prot : Protocol V N K) (sessions : Fin k → Session V N K)
    (ξ : List (Term V N K × Term V N K)) : Finset (Term V N K) :=
  Term.subtermsSet keyToName
    (prot.initKnowledge ∪
     (Finset.univ.biUnion (fun i : Fin k => (sessions i).instInit)) ∪
     stepTerms ξ ∪
     {.name secret})

/-- The finite set of standard non-variable terms `D = {t ∈ T_p | t is standard ∧ t ∉ V}`
(`main.tex:506`). -/
def stdNonVarSet {k : ℕ} (keyToName : K ↪ N) (secret : N)
    (prot : Protocol V N K) (sessions : Fin k → Session V N K)
    (ξ : List (Term V N K × Term V N K)) : Finset (Term V N K) :=
  (constSet keyToName secret prot sessions ξ).filter (fun t => t.IsStandard ∧ ¬ t.IsVar)

theorem stepTerms_subset_constSet {k : ℕ} (keyToName : K ↪ N) (secret : N)
    (prot : Protocol V N K) (sessions : Fin k → Session V N K)
    (ξ : List (Term V N K × Term V N K)) :
    stepTerms ξ ⊆ constSet keyToName secret prot sessions ξ := by
  intro t ht
  exact Term.subset_subtermsSet keyToName _
    (Finset.mem_union_left _ (Finset.mem_union_right _ ht))

theorem initKnowledge_subset_constSet {k : ℕ} (keyToName : K ↪ N) (secret : N)
    (prot : Protocol V N K) (sessions : Fin k → Session V N K)
    (ξ : List (Term V N K × Term V N K)) :
    prot.initKnowledge ⊆ constSet keyToName secret prot sessions ξ := by
  intro t ht
  exact Term.subset_subtermsSet keyToName _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))

theorem secret_mem_constSet {k : ℕ} (keyToName : K ↪ N) (secret : N)
    (prot : Protocol V N K) (sessions : Fin k → Session V N K)
    (ξ : List (Term V N K × Term V N K)) :
    Term.name secret ∈ constSet keyToName secret prot sessions ξ :=
  Term.subset_subtermsSet keyToName _
    (Finset.mem_union_right _ (Finset.mem_singleton_self _))

theorem knowledgeAt_subset_constSet {k : ℕ} (keyToName : K ↪ N) (secret : N)
    (prot : Protocol V N K) (sessions : Fin k → Session V N K)
    (ξ : List (Term V N K × Term V N K)) (m : ℕ) :
    knowledgeAt prot.initKnowledge ξ m ⊆ constSet keyToName secret prot sessions ξ := by
  intro t ht
  simp only [knowledgeAt, Finset.mem_union, List.mem_toFinset, List.mem_map] at ht
  rcases ht with h0 | ⟨p, hp, rfl⟩
  · exact initKnowledge_subset_constSet keyToName secret prot sessions ξ h0
  · exact stepTerms_subset_constSet keyToName secret prot sessions ξ
      (mem_stepTerms.mpr ⟨p, List.mem_of_mem_take hp, Or.inr rfl⟩)

theorem mem_constSet_trans {k : ℕ} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {u v : Term V N K}
    (hu : u ∈ constSet keyToName secret prot sessions ξ)
    (hv : v ∈ Term.subterms keyToName u) :
    v ∈ constSet keyToName secret prot sessions ξ :=
  Term.mem_subtermsSet_trans hu hv

theorem subtermsSet_constSet {k : ℕ} (keyToName : K ↪ N) (secret : N)
    (prot : Protocol V N K) (sessions : Fin k → Session V N K)
    (ξ : List (Term V N K × Term V N K)) :
    Term.subtermsSet keyToName (constSet keyToName secret prot sessions ξ) =
      constSet keyToName secret prot sessions ξ :=
  Term.subtermsSet_subtermsSet keyToName _

theorem mem_constSet {k : ℕ} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {t : Term V N K} :
    t ∈ constSet keyToName secret prot sessions ξ ↔
      ∃ u ∈ prot.initKnowledge ∪
        (Finset.univ.biUnion (fun i : Fin k => (sessions i).instInit)) ∪
        stepTerms ξ ∪ {.name secret}, t ∈ Term.subterms keyToName u := by
  simp [constSet, Term.mem_subtermsSet]

theorem mem_stdNonVarSet {k : ℕ} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {t : Term V N K} :
    t ∈ stdNonVarSet keyToName secret prot sessions ξ ↔
      t ∈ constSet keyToName secret prot sessions ξ ∧ t.IsStandard ∧ ¬ t.IsVar := by
  simp [stdNonVarSet]

theorem step_isNormalized_of_run {k : ℕ} {zero : N} {keyToName : K ↪ N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
    (hrun : IsRunOfSessions zero keyToName prot sessions ξ σ)
    {p : Term V N K × Term V N K} (hp : p ∈ ξ) :
    Term.IsNormalized zero p.1 ∧ Term.IsNormalized zero p.2 := by
  rcases hrun.2.2.1 with ⟨tag, rfl, hpre⟩
  rcases List.mem_map.mp hp with ⟨⟨i, q⟩, hq, rfl⟩
  have hmem_filt : q ∈ (tag.filter (fun x => x.1 == i)).map Prod.snd :=
    List.mem_map.mpr ⟨(i, q), List.mem_filter.mpr ⟨hq, by simp⟩, rfl⟩
  exact (hrun.1 i).2.2.2 q ((hpre i).subset hmem_filt)

/-! ### Observation `obs:honestsends` (`main.tex:509–514`) -/

private theorem perm_filter_append_filter_not {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.Perm (l.filter p ++ l.filter (fun x => !p x))
  | [] => by simp
  | a :: as => by
    have ih := perm_filter_append_filter_not p as
    cases hpa : p a
    · simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.Perm.cons a ih).trans List.perm_middle.symm
    · simp only [List.filter_cons, hpa, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      exact List.Perm.cons a ih

private theorem mem_nfXorSet_exists_term {zero : N} {ts : List (Term V N K)} {v : Term V N K}
    (hv : v ∈ Term.nfXorSet zero ts) :
    ∃ u ∈ ts, v ∈ Term.stdFactors zero (Term.nf zero u) := by
  induction ts with
  | nil => simp at hv
  | cons u us ih =>
    simp only [Term.nfXorSet_cons, Finset.mem_symmDiff] at hv
    rcases hv with ⟨hu, _⟩ | ⟨hus, _⟩
    · exact ⟨u, List.mem_cons_self, hu⟩
    · rcases ih hus with ⟨w, hw, hvw⟩
      exact ⟨w, List.mem_cons_of_mem u hw, hvw⟩

private theorem derivesList_of_forall_derives {zero : N} {keyToName : K ↪ N}
    {X : Finset (Term V N K)} :
    ∀ ls : List (Term V N K), (∀ u ∈ ls, Derivation.Derives zero keyToName X u) →
      ∃ qs : DerivList zero keyToName ls, Derivation.axiomsList qs ⊆ X
  | [], _ => ⟨.nil, by simp⟩
  | a :: as, h => by
    rcases h a List.mem_cons_self with ⟨π, hπ⟩
    rcases derivesList_of_forall_derives as (fun u hu => h u (List.mem_cons_of_mem a hu)) with
      ⟨qs, hqs⟩
    exact ⟨.cons π qs, by
      rw [Derivation.axiomsList_cons]
      exact Finset.union_subset hπ hqs⟩

private theorem ground_derive_of_mem_subtermsSet {zero : N} {keyToName : K ↪ N}
    {R T : Finset (Term V N K)}
    (hTnorm : ∀ u ∈ T, Term.IsNormalized zero u)
    {w : Term V N K} (hw : w ∈ Term.subtermsSet keyToName T) (hwg : w.IsGround) :
    Derivation.Derives zero keyToName
      ((Term.subtermsSet keyToName T).filter
        (fun u => u.IsStandard ∧ u.IsGround ∧ Term.IsNormalized zero u) ∪ R) w := by
  let Y := (Term.subtermsSet keyToName T).filter
    (fun u => u.IsStandard ∧ u.IsGround ∧ Term.IsNormalized zero u)
  have hwnorm : Term.IsNormalized zero w := by
    rcases Term.mem_subtermsSet.mp hw with ⟨u, huT, hwu⟩
    exact Term.isNormalized_of_mem_subterms (hTnorm u huT) hwu
  by_cases hw0 : w = .name zero
  · rw [hw0]; exact Derivation.derives_zero (Y ∪ R)
  · have hsf_Y : ∀ f ∈ Term.stdFactors zero w, f ∈ Y := by
      intro f hf
      have hspec := Term.stdFactors_nf_spec
        (by rwa [hwnorm.nf_eq] : f ∈ Term.stdFactors zero (Term.nf zero w))
      have hffac : f ∈ w.factors := (Term.mem_factors_iff_mem_stdFactors hwnorm hw0).mpr hf
      have hfsub : f ∈ Term.subtermsSet keyToName T :=
        Term.mem_subtermsSet_trans hw (Term.factor_mem_subterms hffac)
      have hfg : f.IsGround := by
        simp only [Term.isGround_iff_vars_eq_empty, Finset.eq_empty_iff_forall_notMem] at hwg ⊢
        intro x hx
        exact hwg x (Term.vars_subset_of_mem_factors hffac hx)
      exact Finset.mem_filter.mpr ⟨hfsub, hspec.1, hfg, hspec.2.2⟩
    let ls := (Term.stdFactors zero w).sort (· ≤ ·)
    rcases derivesList_of_forall_derives (zero := zero) (keyToName := keyToName) (X := Y ∪ R) ls
      (fun f hf => by
        have hfY : f ∈ Y := hsf_Y f ((Finset.mem_sort _).mp hf)
        exact Derivation.derives_of_mem (Finset.mem_union_left _ hfY)
          (Finset.mem_filter.mp hfY).2.2.2) with ⟨qs, hqs⟩
    have hweq : w = Term.nf zero (.xor ls) := by
      rw [← hwnorm.nf_eq, Term.nf_eq_iff_stdFactors_eq, hwnorm.nf_eq, Term.stdFactors_nf_xor]
      have hnd : ls.Nodup := Finset.sort_nodup _ _
      have hspec : ∀ u ∈ ls, u.IsStandard ∧ u ≠ .name zero ∧ Term.IsNormalized zero u := by
        intro u hu
        have hmem : u ∈ Term.stdFactors zero (Term.nf zero w) := by
          rw [hwnorm.nf_eq]; exact (Finset.mem_sort _).mp hu
        exact Term.stdFactors_nf_spec hmem
      rw [Term.nfXorSet_of_nodup_standard hnd hspec]
      ext u
      rw [List.mem_toFinset]
      exact (Finset.mem_sort (· ≤ ·)).symm
    exact ⟨.xor qs hweq, by rw [Derivation.axioms_xor]; exact hqs⟩

private theorem notGround_mem_subtermsSet_of_ground_union {keyToName : K ↪ N}
    {G R T : Finset (Term V N K)}
    (hG : ∀ g ∈ G, g.IsGround) (hRT : R ⊆ T)
    {w : Term V N K} (hwng : ¬ w.IsGround)
    (hwGR : w ∈ Term.subtermsSet keyToName (G ∪ R)) :
    w ∈ Term.subtermsSet keyToName T := by
  rw [Term.subtermsSet_union, Finset.mem_union] at hwGR
  rcases hwGR with hwG | hwR
  · exfalso
    rcases Term.mem_subtermsSet.mp hwG with ⟨g, hg, hwg⟩
    apply hwng
    simp only [Term.isGround_iff_vars_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hg0 : g.vars = ∅ := hG g hg
    have hsub := Term.vars_subset_of_mem_subterms hwg hx
    rw [hg0] at hsub
    exact Finset.notMem_empty x hsub
  · exact Term.subtermsSet_mono hRT hwR

mutual
  /-- Auxiliary: in a normal derivation from `G ∪ R` where `G` consists of ground terms and `R ⊆ T`
  consists of normalized terms, any subproof whose conclusion lies in `st(T)` can be simulated from
  `Y ∪ R`, where `Y = {u ∈ st(T) | u.IsStandard ∧ u.IsGround ∧ u.IsNormalized}`. -/
  private theorem derive_of_normal_ground_split {zero : N} {keyToName : K ↪ N}
      {G R T : Finset (Term V N K)}
      (hG : ∀ g ∈ G, g.IsGround) (hRT : R ⊆ T) (hTnorm : ∀ u ∈ T, Term.IsNormalized zero u) :
      {t : Term V N K} → (π : Derivation zero keyToName t) →
        π.IsNormal → π.axioms ⊆ G ∪ R → t ∈ Term.subtermsSet keyToName T →
        Derivation.Derives zero keyToName
          ((Term.subtermsSet keyToName T).filter
            (fun u => u.IsStandard ∧ u.IsGround ∧ Term.IsNormalized zero u) ∪ R) t
    | t, .ax ht, _, hax, htT => by
      by_cases htg : t.IsGround
      · exact ground_derive_of_mem_subtermsSet hTnorm htT htg
      · have htGR : t ∈ G ∪ R := hax (by simp)
        rcases Finset.mem_union.mp htGR with htG | htR
        · exact absurd (hG t htG) htg
        · exact Derivation.derives_of_mem (Finset.mem_union_right _ htR) ht
    | u, .splitL (t₂ := v) π₁, hnorm, hax, huT => by
      by_cases hug : u.IsGround
      · exact ground_derive_of_mem_subtermsSet hTnorm huT hug
      · have hp_ng : ¬ (Term.pair u v).IsGround := by
          intro hg; apply hug
          simp only [Term.IsGround, Term.vars_pair, Finset.union_eq_empty] at hg
          exact hg.1
        have hst := (Derivation.subterm_property π₁ hnorm.2 (by simpa using hax)).2 hnorm.1
        have hpT : Term.pair u v ∈ Term.subtermsSet keyToName T :=
          notGround_mem_subtermsSet_of_ground_union hG hRT hp_ng
            (hst (Derivation.conc_mem_terms π₁))
        rcases derive_of_normal_ground_split hG hRT hTnorm π₁ hnorm.2 (by simpa using hax) hpT with
          ⟨δ, hδ⟩
        exact ⟨.splitL δ, by simpa using hδ⟩
    | v, .splitR (t₁ := u) π₁, hnorm, hax, hvT => by
      by_cases hvg : v.IsGround
      · exact ground_derive_of_mem_subtermsSet hTnorm hvT hvg
      · have hp_ng : ¬ (Term.pair u v).IsGround := by
          intro hg; apply hvg
          simp only [Term.IsGround, Term.vars_pair, Finset.union_eq_empty] at hg
          exact hg.2
        have hst := (Derivation.subterm_property π₁ hnorm.2 (by simpa using hax)).2 hnorm.1
        have hpT : Term.pair u v ∈ Term.subtermsSet keyToName T :=
          notGround_mem_subtermsSet_of_ground_union hG hRT hp_ng
            (hst (Derivation.conc_mem_terms π₁))
        rcases derive_of_normal_ground_split hG hRT hTnorm π₁ hnorm.2 (by simpa using hax) hpT with
          ⟨δ, hδ⟩
        exact ⟨.splitR δ, by simpa using hδ⟩
    | u, .sdec (v := v) π₁ π₂, hnorm, hax, huT => by
      by_cases hug : u.IsGround
      · exact ground_derive_of_mem_subtermsSet hTnorm huT hug
      · have hs_ng : ¬ (Term.senc u v).IsGround := by
          intro hg; apply hug
          simp only [Term.IsGround, Term.vars_senc, Finset.union_eq_empty] at hg
          exact hg.1
        rw [Derivation.axioms_sdec] at hax
        have hax₁ := Finset.subset_union_left.trans hax
        have hax₂ := Finset.subset_union_right.trans hax
        have hst := (Derivation.subterm_property π₁ hnorm.2.1 hax₁).2 hnorm.1
        have hsT : Term.senc u v ∈ Term.subtermsSet keyToName T :=
          notGround_mem_subtermsSet_of_ground_union hG hRT hs_ng
            (hst (Derivation.conc_mem_terms π₁))
        have hvT : v ∈ Term.subtermsSet keyToName T :=
          Term.mem_subtermsSet_trans hsT (by
            rw [Term.subterms_senc]
            exact Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
        rcases derive_of_normal_ground_split hG hRT hTnorm π₁ hnorm.2.1 hax₁ hsT with ⟨δ₁, hδ₁⟩
        rcases derive_of_normal_ground_split hG hRT hTnorm π₂ hnorm.2.2 hax₂ hvT with ⟨δ₂, hδ₂⟩
        exact ⟨.sdec δ₁ δ₂, by rw [Derivation.axioms_sdec]; exact Finset.union_subset hδ₁ hδ₂⟩
    | u, .adec (k := k) π₁ π₂, hnorm, hax, huT => by
      by_cases hug : u.IsGround
      · exact ground_derive_of_mem_subtermsSet hTnorm huT hug
      · have ha_ng : ¬ (Term.aenc u k).IsGround := by
          intro hg; apply hug; simpa [Term.IsGround] using hg
        rw [Derivation.axioms_adec] at hax
        have hax₁ := Finset.subset_union_left.trans hax
        have hax₂ := Finset.subset_union_right.trans hax
        have hst := (Derivation.subterm_property π₁ hnorm.2.1 hax₁).2 hnorm.1
        have haT : Term.aenc u k ∈ Term.subtermsSet keyToName T :=
          notGround_mem_subtermsSet_of_ground_union hG hRT ha_ng
            (hst (Derivation.conc_mem_terms π₁))
        have hkT : Term.name (keyToName k) ∈ Term.subtermsSet keyToName T :=
          Term.mem_subtermsSet_trans haT (by simp [Term.subterms_aenc])
        rcases derive_of_normal_ground_split hG hRT hTnorm π₁ hnorm.2.1 hax₁ haT with ⟨δ₁, hδ₁⟩
        rcases derive_of_normal_ground_split hG hRT hTnorm π₂ hnorm.2.2 hax₂ hkT with ⟨δ₂, hδ₂⟩
        exact ⟨.adec δ₁ δ₂, by rw [Derivation.axioms_adec]; exact Finset.union_subset hδ₁ hδ₂⟩
    | .pk k, .pk _, _, _, hpT =>
      ground_derive_of_mem_subtermsSet hTnorm hpT (Term.isGround_pk k)
    | .pair u v, .pair π₁ π₂, hnorm, hax, hpT => by
      rw [Derivation.axioms_pair] at hax
      have huT : u ∈ Term.subtermsSet keyToName T :=
        Term.mem_subtermsSet_trans hpT (by
          rw [Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
      have hvT : v ∈ Term.subtermsSet keyToName T :=
        Term.mem_subtermsSet_trans hpT (by
          rw [Term.subterms_pair]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
      rcases derive_of_normal_ground_split hG hRT hTnorm π₁ hnorm.1
        (Finset.subset_union_left.trans hax) huT with ⟨δ₁, hδ₁⟩
      rcases derive_of_normal_ground_split hG hRT hTnorm π₂ hnorm.2
        (Finset.subset_union_right.trans hax) hvT with ⟨δ₂, hδ₂⟩
      exact ⟨.pair δ₁ δ₂, by rw [Derivation.axioms_pair]; exact Finset.union_subset hδ₁ hδ₂⟩
    | .senc u v, .senc π₁ π₂, hnorm, hax, hsT => by
      rw [Derivation.axioms_senc] at hax
      have huT : u ∈ Term.subtermsSet keyToName T :=
        Term.mem_subtermsSet_trans hsT (by
          rw [Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Term.self_mem_subterms _ _)))
      have hvT : v ∈ Term.subtermsSet keyToName T :=
        Term.mem_subtermsSet_trans hsT (by
          rw [Term.subterms_senc]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Term.self_mem_subterms _ _)))
      rcases derive_of_normal_ground_split hG hRT hTnorm π₁ hnorm.1
        (Finset.subset_union_left.trans hax) huT with ⟨δ₁, hδ₁⟩
      rcases derive_of_normal_ground_split hG hRT hTnorm π₂ hnorm.2
        (Finset.subset_union_right.trans hax) hvT with ⟨δ₂, hδ₂⟩
      exact ⟨.senc δ₁ δ₂, by rw [Derivation.axioms_senc]; exact Finset.union_subset hδ₁ hδ₂⟩
    | .aenc u k, .aenc π₁ π₂, hnorm, hax, haT => by
      rw [Derivation.axioms_aenc] at hax
      have huT : u ∈ Term.subtermsSet keyToName T :=
        Term.mem_subtermsSet_trans haT (by simp [Term.subterms_aenc, Term.self_mem_subterms])
      have hkT : Term.pk k ∈ Term.subtermsSet keyToName T :=
        Term.mem_subtermsSet_trans haT (by simp [Term.subterms_aenc])
      rcases derive_of_normal_ground_split hG hRT hTnorm π₁ hnorm.1
        (Finset.subset_union_left.trans hax) huT with ⟨δ₁, hδ₁⟩
      rcases derive_of_normal_ground_split hG hRT hTnorm π₂ hnorm.2
        (Finset.subset_union_right.trans hax) hkT with ⟨δ₂, hδ₂⟩
      exact ⟨.aenc δ₁ δ₂, by rw [Derivation.axioms_aenc]; exact Finset.union_subset hδ₁ hδ₂⟩
    | t, .xor (ts := ts) ps ht, hnorm, hax, htT => by
      let Y := (Term.subtermsSet keyToName T).filter
        (fun u => u.IsStandard ∧ u.IsGround ∧ Term.IsNormalized zero u)
      have hobs := Derivation.obs_lrxor ps ht hnorm
      have haxList : Derivation.axiomsList ps ⊆ G ∪ R := by
        rw [Derivation.axioms_xor] at hax; exact hax
      have hns_T : ∀ w (hw : w ∈ ts), ¬ w.IsStandard → ¬ w.IsGround →
          w ∈ Term.subtermsSet keyToName T := by
        intro w hw hwns hwng
        have hwd : (Derivation.getByMem ps hw).IsDestructor := (hobs.1 w hw hwns).1
        have hwn : (Derivation.getByMem ps hw).IsNormal :=
          Derivation.getByMem_prop ps hw
            ((Derivation.isNormalList_iff_allDeriv ps).mp hnorm.2.2.2.2.2)
        have hwax : (Derivation.getByMem ps hw).axioms ⊆ G ∪ R :=
          (Derivation.getByMem_axioms_subset ps hw).trans haxList
        have hst := (Derivation.subterm_property _ hwn hwax).2 hwd
        exact notGround_mem_subtermsSet_of_ground_union hG hRT hwng
          (hst (Derivation.conc_mem_terms _))
      have hng_T : ∀ u ∈ ts, ¬ u.IsGround → u ∈ Term.subtermsSet keyToName T := by
        intro u hu hung
        by_cases hustd : u.IsStandard
        · by_cases hd : (Derivation.xor ps ht).IsDestructor
          · rcases ((hobs.2 u hu hustd).1 hd).1 with ⟨w, hw, hwns, huw⟩
            have hwng : ¬ w.IsGround := by
              intro hwg; apply hung
              simp only [Term.isGround_iff_vars_eq_empty,
                Finset.eq_empty_iff_forall_notMem] at hwg ⊢
              intro x hx; exact hwg x (Term.vars_subset_of_mem_factors huw hx)
            exact Term.mem_subtermsSet_trans (hns_T w hw hwns hwng) (Term.factor_mem_subterms huw)
          · have hc : (Derivation.xor ps ht).IsConstructor := Classical.not_not.mp hd
            rcases (hobs.2 u hu hustd).2 hc with hut | ⟨w, hw, hwns, huw⟩
            · exact Term.mem_subtermsSet_trans htT (Term.factor_mem_subterms hut)
            · have hwng : ¬ w.IsGround := by
                intro hwg; apply hung
                simp only [Term.isGround_iff_vars_eq_empty,
                Finset.eq_empty_iff_forall_notMem] at hwg ⊢
                intro x hx; exact hwg x (Term.vars_subset_of_mem_factors huw hx)
              exact Term.mem_subtermsSet_trans (hns_T w hw hwns hwng)
                (Term.factor_mem_subterms huw)
        · exact hns_T u hu hustd hung
      have hih_list := derive_of_normal_ground_split_list hG hRT hTnorm ps hnorm.2.2.2.2.2 haxList
      let glist := ts.filter (fun u => decide u.IsGround)
      let nglist := ts.filter (fun u => !decide u.IsGround)
      have hperm : ts.Perm (glist ++ nglist) := perm_filter_append_filter_not _ ts
      have hts_sf : Term.stdFactors zero t =
          symmDiff (Term.nfXorSet zero glist) (Term.nfXorSet zero nglist) := by
        have hp := congrArg (Term.stdFactors zero) (Term.nf_xor_perm (zero := zero) hperm)
        rw [← ht, Term.nf_xor_append, Term.stdFactors_nf_xor,
          Term.nfXorSet_cons, Term.nfXorSet_cons, Term.nfXorSet_nil,
          Term.nf_nf, Term.nf_nf, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor] at hp
        have heq : symmDiff (Term.nfXorSet zero nglist) ∅ = Term.nfXorSet zero nglist :=
          symmDiff_bot _
        rw [heq] at hp
        exact hp
      let Sg := Term.nfXorSet zero glist
      have hSg_Y : ∀ f ∈ Sg, f ∈ Y := by
        intro f hf
        have hspec : f.IsStandard ∧ f ≠ .name zero ∧ Term.IsNormalized zero f := by
          have hmem : f ∈ Term.stdFactors zero (Term.nf zero (.xor glist)) := by
            rw [Term.stdFactors_nf_xor]; exact hf
          exact Term.stdFactors_nf_spec hmem
        have hfg : f.IsGround := by
          rcases mem_nfXorSet_exists_term hf with ⟨u, hu, hfu⟩
          have hu_filt := List.mem_filter.mp hu
          have hug : u.IsGround := of_decide_eq_true hu_filt.2
          have hunorm : Term.IsNormalized zero u :=
            Derivation.isNormalized_conc (Derivation.getByMem ps hu_filt.1)
          rw [hunorm.nf_eq] at hfu
          have hunz : u ≠ .name zero := fun h => by
            rw [h, Term.stdFactors_name_zero] at hfu; exact Finset.notMem_empty f hfu
          have hffac : f ∈ u.factors := (Term.mem_factors_iff_mem_stdFactors hunorm hunz).mpr hfu
          simp only [Term.isGround_iff_vars_eq_empty, Finset.eq_empty_iff_forall_notMem] at hug ⊢
          intro x hx
          exact hug x (Term.vars_subset_of_mem_factors hffac hx)
        have hfT : f ∈ Term.subtermsSet keyToName T := by
          by_cases hft : f ∈ Term.stdFactors zero t
          · have htnz : t ≠ .name zero := fun h => by
              rw [h, Term.stdFactors_name_zero] at hft; exact Finset.notMem_empty f hft
            have htnorm : Term.IsNormalized zero t := Derivation.isNormalized_conc (.xor ps ht)
            have hffac : f ∈ t.factors :=
              (Term.mem_factors_iff_mem_stdFactors htnorm htnz).mpr hft
            exact Term.mem_subtermsSet_trans htT (Term.factor_mem_subterms hffac)
          · have hfng : f ∈ Term.nfXorSet zero nglist := by
              by_contra hnot
              apply hft
              rw [hts_sf, Finset.mem_symmDiff]
              exact Or.inl ⟨hf, hnot⟩
            rcases mem_nfXorSet_exists_term hfng with ⟨u, hu, hfu⟩
            have hu_filt := List.mem_filter.mp hu
            have hung : ¬ u.IsGround := by simpa using hu_filt.2
            have huT : u ∈ Term.subtermsSet keyToName T := hng_T u hu_filt.1 hung
            have hunorm : Term.IsNormalized zero u :=
              Derivation.isNormalized_conc (Derivation.getByMem ps hu_filt.1)
            rw [hunorm.nf_eq] at hfu
            have hunz : u ≠ .name zero := fun h => by
              rw [h, Term.stdFactors_name_zero] at hfu; exact Finset.notMem_empty f hfu
            have hffac : f ∈ u.factors :=
              (Term.mem_factors_iff_mem_stdFactors hunorm hunz).mpr hfu
            exact Term.mem_subtermsSet_trans huT (Term.factor_mem_subterms hffac)
        exact Finset.mem_filter.mpr ⟨hfT, hspec.1, hfg, hspec.2.2⟩
      let gls := Sg.sort (· ≤ ·)
      rcases derivesList_of_forall_derives (zero := zero) (keyToName := keyToName) (X := Y ∪ R)
        (gls ++ nglist) (fun u hu => by
          rcases List.mem_append.mp hu with h1 | h2
          · have huY : u ∈ Y := hSg_Y u ((Finset.mem_sort _).mp h1)
            exact Derivation.derives_of_mem (Finset.mem_union_left _ huY)
              (Finset.mem_filter.mp huY).2.2.2
          · have hu_filt := List.mem_filter.mp h2
            have hung : ¬ u.IsGround := by simpa using hu_filt.2
            exact hih_list u hu_filt.1 (hng_T u hu_filt.1 hung)) with ⟨qs, hqs⟩
      have hteq : t = Term.nf zero (.xor (gls ++ nglist)) := by
        have htnorm : Term.IsNormalized zero t := Derivation.isNormalized_conc (.xor ps ht)
        rw [← htnorm.nf_eq, Term.nf_eq_iff_stdFactors_eq, htnorm.nf_eq, Term.nf_xor_append,
          Term.stdFactors_nf_xor, Term.nfXorSet_cons, Term.nfXorSet_cons, Term.nfXorSet_nil,
          Term.nf_nf, Term.nf_nf, Term.stdFactors_nf_xor, Term.stdFactors_nf_xor]
        have heq : symmDiff (Term.nfXorSet zero nglist) ∅ = Term.nfXorSet zero nglist :=
          symmDiff_bot _
        rw [heq, hts_sf]
        congr 1
        have hnd : gls.Nodup := Finset.sort_nodup _ _
        have hspec : ∀ u ∈ gls, u.IsStandard ∧ u ≠ .name zero ∧ Term.IsNormalized zero u := by
          intro u hu
          have hmem : u ∈ Term.stdFactors zero (Term.nf zero (.xor glist)) := by
            rw [Term.stdFactors_nf_xor]; exact (Finset.mem_sort _).mp hu
          exact Term.stdFactors_nf_spec hmem
        rw [Term.nfXorSet_of_nodup_standard hnd hspec]
        ext u
        rw [List.mem_toFinset]
        exact (Finset.mem_sort (· ≤ ·)).symm
      exact ⟨.xor qs hteq, by rw [Derivation.axioms_xor]; exact hqs⟩

  private theorem derive_of_normal_ground_split_list {zero : N} {keyToName : K ↪ N}
      {G R T : Finset (Term V N K)}
      (hG : ∀ g ∈ G, g.IsGround) (hRT : R ⊆ T) (hTnorm : ∀ u ∈ T, Term.IsNormalized zero u) :
      {ls : List (Term V N K)} → (qs : DerivList zero keyToName ls) →
        Derivation.IsNormalList qs → Derivation.axiomsList qs ⊆ G ∪ R →
        ∀ u ∈ ls, u ∈ Term.subtermsSet keyToName T →
          Derivation.Derives zero keyToName
            ((Term.subtermsSet keyToName T).filter
              (fun w => w.IsStandard ∧ w.IsGround ∧ Term.IsNormalized zero w) ∪ R) u
    | _, .nil, _, _, _, hu, _ => absurd hu (by simp)
    | a :: as, .cons π qs', hqn, hax, u, hu, huT => by
      have hπn := ((Derivation.isNormalList_cons_iff π qs').mp hqn).1
      have hqn' := ((Derivation.isNormalList_cons_iff π qs').mp hqn).2
      rw [Derivation.axiomsList_cons] at hax
      have hhead := derive_of_normal_ground_split hG hRT hTnorm π hπn
        (Finset.subset_union_left.trans hax)
      have htail := derive_of_normal_ground_split_list hG hRT hTnorm qs' hqn'
        (Finset.subset_union_right.trans hax)
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hhead huT
      · exact htail u hu' huT
end

private theorem filter_prefix_of_prefix {α : Type*} (p : α → Bool) {l₁ l₂ : List α}
    (h : l₁ <+: l₂) : l₁.filter p <+: l₂.filter p := by
  rcases h with ⟨t, rfl⟩
  rw [List.filter_append]
  exact ⟨t.filter p, rfl⟩

/-- **Observation `obs:honestsends`** (`main.tex:509–514`): for every step index `m < ξ.length`,
there exists a finite set of ground standard non-variable normalized terms
`Y ⊆ stdNonVarSet keyToName secret prot sessions ξ` such that
`Y ∪ receivesUpTo ξ m ⊢_dy (ξ[m]).2`. Proved unconditionally without assuming normalization of
`Xᵢτᵢ`. -/
theorem obs_honest_sends {k : ℕ} {zero : N} {keyToName : K ↪ N} {secret : N}
    {prot : Protocol V N K} {sessions : Fin k → Session V N K}
    {ξ : List (Term V N K × Term V N K)} {σ : Subst V N K}
    (hprot : prot.WellFormed zero keyToName)
    (hrun : IsRunOfSessions zero keyToName prot sessions ξ σ)
    {m : ℕ} (hm : m < ξ.length) :
    ∃ Y : Finset (Term V N K),
      Y ⊆ stdNonVarSet keyToName secret prot sessions ξ ∧
      (∀ u ∈ Y, u.IsGround ∧ Term.IsNormalized zero u) ∧
      Derivation.Derives zero keyToName (Y ∪ receivesUpTo ξ m) (ξ[m]).2 := by
  rcases hrun.2.2.1 with ⟨tag, htag_map, hpre⟩
  have hm_tag : m < tag.length := by rw [← htag_map, List.length_map] at hm; exact hm
  let i : Fin k := (tag[m]).1
  let tagM := tag.take (m + 1)
  let projM := (tagM.filter (fun p => p.1 == i)).map Prod.snd
  have hproj_pre : projM <+: (sessions i).instSteps := by
    have h1 : tagM.filter (fun p => p.1 == i) <+: tag.filter (fun p => p.1 == i) :=
      filter_prefix_of_prefix _ (List.take_prefix (m + 1) tag)
    rcases h1 with ⟨rest, hrest⟩
    exact List.IsPrefix.trans
      ⟨rest.map Prod.snd, by dsimp only [projM]; rw [← List.map_append, hrest]⟩ (hpre i)
  have htake_eq : tagM = tag.take m ++ [tag[m]] := by
    dsimp only [tagM]
    rw [List.take_add_one]
    simp [hm_tag]
  have hproj_eq : projM =
      ((tag.take m).filter (fun p => p.1 == i)).map Prod.snd ++ [(tag[m]).2] := by
    dsimp only [projM]
    rw [htake_eq, List.filter_append, List.map_append]
    simp [i]
  have hproj_ne : projM ≠ [] := by rw [hproj_eq]; simp
  let j := projM.length - 1
  have hj_proj : j + 1 = projM.length := Nat.sub_add_cancel (List.length_pos_of_ne_nil hproj_ne)
  have hj_lt_inst : j < (sessions i).instSteps.length := by
    have hlen := hproj_pre.length_le
    omega
  have hj_lt_role : j < (sessions i).role.steps.length := by
    simpa [Session.instSteps] using hj_lt_inst
  have hproj_getLast : projM[j]'(by omega) = ξ[m] := by
    have h1 : projM[j]'(by omega) = (tag[m]).2 := by
      have hlen1 : (((tag.take m).filter (fun p => p.1 == i)).map Prod.snd).length = j := by
        have hlen := congrArg List.length hproj_eq
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      simp only [hproj_eq]
      rw [List.getElem_append_right (by omega)]
      simp [hlen1]
    have h2 : (tag[m]).2 = ξ[m] := by
      have := congrArg (fun l => l[m]?) htag_map
      simpa [hm_tag, hm] using this
    exact h1.trans h2
  have hproj_getElem : ∀ l (hl : l < projM.length),
      projM[l] = (sessions i).instSteps[l]'(lt_of_lt_of_le hl hproj_pre.length_le) := by
    intro l hl
    rcases hproj_pre with ⟨rest, hrest⟩
    simp [← hrest, List.getElem_append_left hl]
  have hstep_j : (sessions i).instSteps[j] = ξ[m] := by
    rw [← hproj_getElem j (by omega), hproj_getLast]
  have hsend_eq : (sessions i).honSubst.apply ((sessions i).role.steps[j]).2 = (ξ[m]).2 := by
    have := congrArg Prod.snd hstep_j
    simpa [Session.instSteps] using this
  have hwf_role := hprot.2 (sessions i).role (hrun.1 i).1
  rcases hwf_role.2.2.2 j hj_lt_role with ⟨π₀, hπ₀_ax⟩
  let π₁ := Derivation.substDeriv (sessions i).honSubst π₀
  have hconc_eq : Term.nf zero ((sessions i).honSubst.apply ((sessions i).role.steps[j]).2) =
      (ξ[m]).2 := by
    rw [hsend_eq]
    exact (step_isNormalized_of_run hrun (List.getElem_mem hm)).2.nf_eq
  let π₂ := Derivation.castConc hconc_eq π₁
  rcases Derivation.exists_normal_derivation (X := π₂.axioms) ⟨π₂, Finset.Subset.refl _⟩ with
    ⟨π, hπn, hπax⟩
  let G := (sessions i).honSubst.nfApplySet zero (sessions i).role.initTerms
  let R := receivesUpTo ξ m
  let T := insert (ξ[m]).2 R
  have hG : ∀ g ∈ G, g.IsGround := by
    intro g hg
    rcases Subst.mem_nfApplySet.mp hg with ⟨u, hu, rfl⟩
    have hgu : ((sessions i).honSubst.apply u).IsGround :=
      Session.instInit_isGround hprot (hrun.1 i) (Subst.mem_applySet.mpr ⟨u, hu, rfl⟩)
    simp only [Term.isGround_iff_vars_eq_empty, Finset.eq_empty_iff_forall_notMem] at hgu ⊢
    intro x hx
    exact hgu x (Term.vars_nf_subset zero _ hx)
  have hax_GR : π.axioms ⊆ G ∪ R := by
    refine hπax.trans ?_
    rw [Derivation.axioms_castConc, Derivation.axioms_substDeriv]
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    have ha' := hπ₀_ax ha
    rcases Finset.mem_union.mp ha' with ha_init | ha_rec
    · exact Finset.mem_union_left _ (Subst.mem_nfApplySet.mpr ⟨a, ha_init, rfl⟩)
    · apply Finset.mem_union_right
      rcases mem_receivesUpTo.mp ha_rec with ⟨l, hlj, hllen, rfl⟩
      have hl_proj : l < projM.length := by omega
      have hmem_proj : projM[l] ∈ projM := List.getElem_mem hl_proj
      have hmem_tagM : projM[l] ∈ tagM.map Prod.snd := by
        rcases List.mem_map.mp hmem_proj with ⟨p, hp, hp2⟩
        exact List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, hp2⟩
      have htagM_eq : tagM.map Prod.snd = ξ.take (m + 1) := by
        rw [← htag_map, List.map_take]
      rw [htagM_eq] at hmem_tagM
      have hproj_l : (projM[l]).1 = (sessions i).honSubst.apply ((sessions i).role.steps[l]).1 := by
        have := congrArg Prod.fst (hproj_getElem l hl_proj)
        simpa [Session.instSteps] using this
      have hrec_norm : Term.IsNormalized zero (projM[l]).1 :=
        (step_isNormalized_of_run hrun (List.mem_of_mem_take hmem_tagM)).1
      rw [← hproj_l, hrec_norm.nf_eq]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨projM[l], hmem_tagM, rfl⟩)
  have hTnorm : ∀ u ∈ T, Term.IsNormalized zero u := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huR
    · exact (step_isNormalized_of_run hrun (List.getElem_mem hm)).2
    · rcases mem_receivesUpTo.mp huR with ⟨l, _, hllen, rfl⟩
      exact (step_isNormalized_of_run hrun (List.getElem_mem hllen)).1
  have hsT : (ξ[m]).2 ∈ Term.subtermsSet keyToName T :=
    Term.subset_subtermsSet keyToName T (Finset.mem_insert_self _ _)
  let Y := (Term.subtermsSet keyToName T).filter
    (fun u => u.IsStandard ∧ u.IsGround ∧ Term.IsNormalized zero u)
  have hder := derive_of_normal_ground_split hG (Finset.subset_insert _ _) hTnorm π hπn hax_GR hsT
  refine ⟨Y, ?_, ?_, hder⟩
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huT, hustd, hug, _⟩
    have hTsub : T ⊆ stepTerms ξ := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwR
      · exact mem_stepTerms.mpr ⟨ξ[m], List.getElem_mem hm, Or.inr rfl⟩
      · rcases mem_receivesUpTo.mp hwR with ⟨l, _, hllen, rfl⟩
        exact mem_stepTerms.mpr ⟨ξ[l], List.getElem_mem hllen, Or.inl rfl⟩
    have hu_const : u ∈ constSet keyToName secret prot sessions ξ := by
      have hsub := Term.subtermsSet_mono
        (hTsub.trans (stepTerms_subset_constSet keyToName secret prot sessions ξ)) huT
      unfold constSet at hsub ⊢
      rwa [Term.subtermsSet_subtermsSet] at hsub
    have hunotvar : ¬ u.IsVar := by
      cases u with
      | var x => exact absurd hug (Term.not_isGround_var x)
      | name _ | pk _ | pair _ _ | senc _ _ | aenc _ _ | xor _ => simp [Term.IsVar]
    exact mem_stdNonVarSet.mpr ⟨hu_const, hustd, hunotvar⟩
  · intro u hu
    exact (Finset.mem_filter.mp hu).2.2

end Protocols

end Papers.arxiv_2506_24072
