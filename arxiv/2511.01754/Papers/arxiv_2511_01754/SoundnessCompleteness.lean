module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold Beckmann, Anton Setzer, "Access
   Hoare Logic", arXiv:2511.01754, https://arxiv.org/abs/2511.01754. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01754.WhileLang

/-!
# Soundness, Completeness, and Admissible Rules of Access Hoare Logic

Formalization of Section 6 of Arnold Beckmann and Anton Setzer,
*Access Hoare Logic* (`arXiv:2511.01754`).

## Main results

- `Papers.arxiv_2511_01754.soundness`: Theorem 6.1 (Soundness of `aHl`).
- `strongestPre_provable`: Proposition 6.3: `⊢ ⟨P^s_C(Q)⟩ C ⟨Q⟩` for every program `C` and
  predicate `Q`.
- `Papers.arxiv_2511_01754.completeness`: Theorem 6.2 (Completeness of `aHl`).
- `Papers.arxiv_2511_01754.accessHoareProvable_iff_accessHoareTriple`: combined soundness
  and completeness equivalence `⊢ ⟨P⟩ C ⟨Q⟩ ↔ ⟨P⟩ C ⟨Q⟩`.
- `Papers.arxiv_2511_01754.admissible_and` and
  `Papers.arxiv_2511_01754.admissible_or`: admissibility of the conjunction and disjunction
  rules in `aHl` (Section 6).
-/

public section

namespace Papers.arxiv_2511_01754

universe u v

section SoundnessCompleteness

variable {Var : Type u} {Val : Var → Type v} [DecidableEq Var]

/-- Theorem 6.1 (Soundness of `aHl`):
if `⟨P⟩ c ⟨Q⟩` is provable in `aHl`, then `⟨P⟩ c ⟨Q⟩` is true. -/
theorem soundness {P Q : State Var Val → Prop} {c : Cmd Var Val}
    (h : AccessHoareProvable P c Q) :
    AccessHoareTriple (whileLTS Var Val) P c Q := by
  induction h with
  | skip P => exact sound_skip P
  | assign P v e => exact sound_assign P v e
  | conseq hp _ hq ih => exact sound_conseq hp ih hq
  | seq _ _ ih₁ ih₂ => exact sound_seq ih₁ ih₂
  | ite _ _ ih₁ ih₂ => exact sound_ite ih₁ ih₂
  | whileDo _ ih => exact sound_while ih

/-! ### Strongest Precondition Identities (Proof of Proposition 6.3) -/

/-- Strongest precondition of `skip`: `P^s_{skip}(Q) ↔ Q`. -/
theorem strongestPre_skip_iff {Q : State Var Val → Prop} {s : State Var Val} :
    strongestPre (whileLTS Var Val) .skip Q s ↔ Q s := by
  constructor
  · intro h
    obtain ⟨s', htr, hq⟩ := strongestPre_iff.mp h
    have heq : s' = s := exec_skip_iff.mp ((whileLTS_tr_iff s s' .skip).mp htr)
    exact heq ▸ hq
  · intro hq
    exact strongestPre_iff.mpr ⟨s, (whileLTS_tr_iff s s .skip).mpr (.skip s), hq⟩

/-- Strongest precondition operator for `skip` is the identity function on predicates. -/
theorem strongestPre_skip_eq (Q : State Var Val → Prop) :
    strongestPre (whileLTS Var Val) .skip Q = Q :=
  funext fun _ ↦ propext strongestPre_skip_iff

/-- Strongest precondition of assignment: `P^s_{v := e}(Q) ↔ Q[e/v]`. -/
theorem strongestPre_assign_iff {v : Var} {e : State Var Val → Val v}
    {Q : State Var Val → Prop} {s : State Var Val} :
    strongestPre (whileLTS Var Val) (.assign v e) Q s ↔ subst Q v e s := by
  constructor
  · intro h
    obtain ⟨s', htr, hq⟩ := strongestPre_iff.mp h
    have heq : s' = Function.update s v (e s) :=
      exec_assign_iff.mp ((whileLTS_tr_iff s s' (.assign v e)).mp htr)
    exact subst_iff.mpr (heq ▸ hq)
  · intro hq
    exact strongestPre_iff.mpr
      ⟨Function.update s v (e s),
        (whileLTS_tr_iff s _ (.assign v e)).mpr (.assign v e s),
        subst_iff.mp hq⟩

/-- Strongest precondition operator for assignment equals semantic substitution `Q[e/v]`. -/
theorem strongestPre_assign_eq (v : Var) (e : State Var Val → Val v)
    (Q : State Var Val → Prop) :
    strongestPre (whileLTS Var Val) (.assign v e) Q = subst Q v e :=
  funext fun _ ↦ propext strongestPre_assign_iff

/-- Strongest precondition of sequential composition:
`P^s_{c₁; c₂}(Q) ↔ P^s_{c₁}(P^s_{c₂}(Q))`. -/
theorem strongestPre_seq_iff {c₁ c₂ : Cmd Var Val} {Q : State Var Val → Prop}
    {s : State Var Val} :
    strongestPre (whileLTS Var Val) (.seq c₁ c₂) Q s ↔
      strongestPre (whileLTS Var Val) c₁ (strongestPre (whileLTS Var Val) c₂ Q) s := by
  constructor
  · intro h
    obtain ⟨s', htr, hq⟩ := strongestPre_iff.mp h
    obtain ⟨s'', h₁, h₂⟩ := exec_seq_iff.mp ((whileLTS_tr_iff s s' (.seq c₁ c₂)).mp htr)
    exact strongestPre_iff.mpr
      ⟨s'', (whileLTS_tr_iff s s'' c₁).mpr h₁,
        strongestPre_iff.mpr ⟨s', (whileLTS_tr_iff s'' s' c₂).mpr h₂, hq⟩⟩
  · intro h
    obtain ⟨s'', h₁, h₂⟩ := strongestPre_iff.mp h
    obtain ⟨s', h₂', hq⟩ := strongestPre_iff.mp h₂
    exact strongestPre_iff.mpr
      ⟨s', (whileLTS_tr_iff s s' (.seq c₁ c₂)).mpr
        (.seq ((whileLTS_tr_iff s s'' c₁).mp h₁) ((whileLTS_tr_iff s'' s' c₂).mp h₂')), hq⟩

/-- Strongest precondition operator composition law: `P^s_{c₁; c₂} = P^s_{c₁} ∘ P^s_{c₂}`. -/
theorem strongestPre_seq_eq (c₁ c₂ : Cmd Var Val) :
    strongestPre (whileLTS Var Val) (.seq c₁ c₂) =
      strongestPre (whileLTS Var Val) c₁ ∘ strongestPre (whileLTS Var Val) c₂ :=
  funext fun _ ↦ funext fun _ ↦ propext strongestPre_seq_iff

/-- Conditional entailment eq. (3):
`P^s_{c₁}(Q) → (b → P^s_{if b then c₁ else c₂}(Q))`. -/
theorem strongestPre_ite_then_entails {b : State Var Val → Prop} {c₁ c₂ : Cmd Var Val}
    {Q : State Var Val → Prop} :
    Entails (strongestPre (whileLTS Var Val) c₁ Q)
      (fun s ↦ b s → strongestPre (whileLTS Var Val) (.ite b c₁ c₂) Q s) := by
  refine entails_iff.mpr fun s h hb ↦ ?_
  obtain ⟨s', htr, hq⟩ := strongestPre_iff.mp h
  exact strongestPre_iff.mpr
    ⟨s', (whileLTS_tr_iff s s' (.ite b c₁ c₂)).mpr
      (.ite_true hb ((whileLTS_tr_iff s s' c₁).mp htr)), hq⟩

/-- Conditional entailment eq. (4):
`P^s_{c₂}(Q) → (¬b → P^s_{if b then c₁ else c₂}(Q))`. -/
theorem strongestPre_ite_else_entails {b : State Var Val → Prop} {c₁ c₂ : Cmd Var Val}
    {Q : State Var Val → Prop} :
    Entails (strongestPre (whileLTS Var Val) c₂ Q)
      (fun s ↦ ¬ b s → strongestPre (whileLTS Var Val) (.ite b c₁ c₂) Q s) := by
  refine entails_iff.mpr fun s h hnb ↦ ?_
  obtain ⟨s', htr, hq⟩ := strongestPre_iff.mp h
  exact strongestPre_iff.mpr
    ⟨s', (whileLTS_tr_iff s s' (.ite b c₁ c₂)).mpr
      (.ite_false hnb ((whileLTS_tr_iff s s' c₂).mp htr)), hq⟩

/-- While-loop entailment eq. (5):
`P^s_c(P) → (b → P)` where `P = P^s_{while b do c}(Q)`. -/
theorem strongestPre_while_body_entails {b : State Var Val → Prop} {c : Cmd Var Val}
    {Q : State Var Val → Prop} :
    Entails
      (strongestPre (whileLTS Var Val) c (strongestPre (whileLTS Var Val) (.whileDo b c) Q))
      (fun s ↦ b s → strongestPre (whileLTS Var Val) (.whileDo b c) Q s) := by
  refine entails_iff.mpr fun s h hb ↦ ?_
  obtain ⟨s', hstep, hp⟩ := strongestPre_iff.mp h
  obtain ⟨s'', hw, hq⟩ := strongestPre_iff.mp hp
  exact strongestPre_iff.mpr
    ⟨s'', (whileLTS_tr_iff s s'' (.whileDo b c)).mpr
      (.while_true hb ((whileLTS_tr_iff s s' c).mp hstep)
        ((whileLTS_tr_iff s' s'' (.whileDo b c)).mp hw)), hq⟩

/-- While-loop exit entailment (`★` in proof of Proposition 6.3):
`Q → (¬b → P^s_{while b do c}(Q))`. -/
theorem strongestPre_while_exit_entails {b : State Var Val → Prop} {c : Cmd Var Val}
    {Q : State Var Val → Prop} :
    Entails Q (fun s ↦ ¬ b s → strongestPre (whileLTS Var Val) (.whileDo b c) Q s) :=
  entails_iff.mpr fun s hq hnb ↦
    strongestPre_iff.mpr ⟨s, (whileLTS_tr_iff s s (.whileDo b c)).mpr (.while_false hnb), hq⟩

/-- Proposition 6.3:
for any program `c` and predicate `Q`, `⟨P^s_c(Q)⟩ c ⟨Q⟩` is provable in `aHl`. -/
theorem strongestPre_provable (c : Cmd Var Val) (Q : State Var Val → Prop) :
    AccessHoareProvable (strongestPre (whileLTS Var Val) c Q) c Q := by
  induction c generalizing Q with
  | skip =>
    exact .conseq (entails_iff.mpr fun _ h ↦ strongestPre_skip_iff.mpr h)
      (.skip Q) (entails_refl Q)
  | assign v e =>
    exact .conseq (entails_iff.mpr fun _ h ↦ strongestPre_assign_iff.mpr h)
      (.assign Q v e) (entails_refl Q)
  | seq c₁ c₂ ih₁ ih₂ =>
    exact .conseq
      (entails_iff.mpr fun _ h ↦ strongestPre_seq_iff.mpr h)
      (.seq (ih₁ (strongestPre (whileLTS Var Val) c₂ Q)) (ih₂ Q))
      (entails_refl Q)
  | ite b c₁ c₂ ih₁ ih₂ =>
    refine .ite ?_ ?_
    · exact .conseq strongestPre_ite_then_entails (ih₁ Q) (entails_refl Q)
    · exact .conseq strongestPre_ite_else_entails (ih₂ Q) (entails_refl Q)
  | whileDo b c ih =>
    let P := strongestPre (whileLTS Var Val) (.whileDo b c) Q
    have hbody : AccessHoareProvable (fun s ↦ b s → P s) c P :=
      .conseq strongestPre_while_body_entails (ih P) (entails_refl P)
    exact .conseq (entails_refl P) (.whileDo hbody) strongestPre_while_exit_entails

/-- Theorem 6.2 (Completeness of `aHl`):
if `⟨P⟩ c ⟨Q⟩` is true, then `⟨P⟩ c ⟨Q⟩` is provable in `aHl`. -/
theorem completeness {P Q : State Var Val → Prop} {c : Cmd Var Val}
    (h : AccessHoareTriple (whileLTS Var Val) P c Q) :
    AccessHoareProvable P c Q := by
  have hent : Entails (strongestPre (whileLTS Var Val) c Q) P :=
    (isStrongestPrecondition_iff.mp
      (isStrongestPrecondition_strongestPre (whileLTS Var Val) c Q) P).mp h
  exact .conseq hent (strongestPre_provable c Q) (entails_refl Q)

/-- Combined soundness and completeness of `aHl` (Theorems 6.1 and 6.2):
`⊢ ⟨P⟩ c ⟨Q⟩` iff `⟨P⟩ c ⟨Q⟩` is semantically valid. -/
theorem accessHoareProvable_iff_accessHoareTriple {P Q : State Var Val → Prop}
    {c : Cmd Var Val} :
    AccessHoareProvable P c Q ↔ AccessHoareTriple (whileLTS Var Val) P c Q :=
  ⟨soundness, completeness⟩

/-- Admissible conjunction rule for `aHl` (Section 6):
from `⊢ ⟨P₁⟩ c ⟨Q₁⟩` and `⊢ ⟨P₂⟩ c ⟨Q₂⟩`, infer `⊢ ⟨P₁ ∧ P₂⟩ c ⟨Q₁ ∧ Q₂⟩`. -/
theorem admissible_and {P₁ P₂ Q₁ Q₂ : State Var Val → Prop} {c : Cmd Var Val}
    (h₁ : AccessHoareProvable P₁ c Q₁) (h₂ : AccessHoareProvable P₂ c Q₂) :
    AccessHoareProvable (fun s ↦ P₁ s ∧ P₂ s) c (fun s' ↦ Q₁ s' ∧ Q₂ s') :=
  completeness (accessHoareTriple_and (soundness h₁) (soundness h₂))

/-- Admissible disjunction rule for `aHl` (Section 6):
from `⊢ ⟨P₁⟩ c ⟨Q₁⟩` and `⊢ ⟨P₂⟩ c ⟨Q₂⟩`, infer `⊢ ⟨P₁ ∨ P₂⟩ c ⟨Q₁ ∨ Q₂⟩`. -/
theorem admissible_or {P₁ P₂ Q₁ Q₂ : State Var Val → Prop} {c : Cmd Var Val}
    (h₁ : AccessHoareProvable P₁ c Q₁) (h₂ : AccessHoareProvable P₂ c Q₂) :
    AccessHoareProvable (fun s ↦ P₁ s ∨ P₂ s) c (fun s' ↦ Q₁ s' ∨ Q₂ s') :=
  completeness (accessHoareTriple_or (soundness h₁) (soundness h₂))

end SoundnessCompleteness

end Papers.arxiv_2511_01754
