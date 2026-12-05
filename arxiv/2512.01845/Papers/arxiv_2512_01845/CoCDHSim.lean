module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pericle Perazzo, Massimiliano Mattei,
   Giuseppe Anastasi, Marco Avvenuti, Gianluca Dini, Giuseppe Lettieri, Carlo Vallati, "JPEGs
   Just Got Snipped: Croppable Signatures Against Deepfake Images", arXiv:2512.01845,
   https://arxiv.org/abs/2512.01845, DOI: https://doi.org/10.1109/IJCNN64981.2025.11227387.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01845.SecurityGame
import CslibFrontier.Probability.PMF.Bind

/-!
# Online Co-CDH Simulator, Invariants, and Identical-Until-Abort Coupling

Provides the online random-oracle and signing-oracle simulation machinery backing the Co-CDH
reduction in `Papers.arxiv_2512_01845.Security` for Perazzo et al., *"JPEGs Just Got Snipped:
Croppable Signatures Against Deepfake Images"* (`arXiv:2512.01845`, Section 3
`sec:proposed_method`, `main.tex:39, 76, 200-206, 240-241`):

- **Simulation table and projection (`SimTable`, `SimState`, `projTable`, `TableWf`, `firstIdx`)**:
  tracks unique chronological first-query indices alongside uniform `ZMod r` blinding masks and
  projects identically onto the real lazy random oracle `ROMSignature.oracle`.
- **Step A (`idealSim_proj_eq_realFixed`, `bind_uniform_realFixed_eq_realGame`)**: shows that the
  projected ideal simulator distributes identically to the real croppable EUF-CMA game once the
  target signing query's ephemeral key `α ∈ (ℤ_r)ˣ` is averaged uniformly.
- **Step B (`realCoCdh_eq_idealSim_of_not_aborted`, `simInv_idealSim`)**: establishes pointwise
  `PMF` equality between the computable Co-CDH simulator and its ideal twin on all non-aborting
  traces, together with the three-part simulation invariant `SimInv`.
-/

public section

namespace Papers.arxiv_2512_01845

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open scoped ENNReal NNReal

section SimCore

variable (P : PairingGroupFamily) (d : P.G₀.Desc)
variable {BasePK BaseSK BaseSig : Type}

/-- Simulation random-oracle table mapping each queried block message to its unique first-query
index `idx : ℕ` and fresh scalar mask `ρ : ZMod (P.G₀.order d)`. -/
abbrev SimTable (P : PairingGroupFamily) (d : P.G₀.Desc) : Type :=
  List (List Bool × (ℕ × ZMod (P.G₀.order d)))

/-- State threaded through the Co-CDH reduction and its ideal twin:
`(table, signed, aborted)`. -/
abbrev SimState (P : PairingGroupFamily) (d : P.G₀.Desc) : Type :=
  SimTable P d × List (ImageGrid (List Bool) × P.G₁.Carrier d) × Bool

/-- Group element assigned to table entry `(idx, ρ)`: embeds the Co-CDH challenge `v₀` at the
guessed hash index `jStar` and uses `ρ • P₁` everywhere else. -/
def simEval (v₀ : P.G₀.Carrier d) (jStar : ℕ) (idx : ℕ)
    (ρ : ZMod (P.G₀.order d)) : P.G₀.Carrier d :=
  if idx = jStar then ρ • P.G₀.generator d + v₀ else ρ • P.G₀.generator d

/-- Value of `simEval` at the embedded challenge index `jStar`. -/
theorem simEval_self (v₀ : P.G₀.Carrier d) (jStar : ℕ) (ρ : ZMod (P.G₀.order d)) :
    simEval P d v₀ jStar jStar ρ = ρ • P.G₀.generator d + v₀ := by
  simp [simEval]

/-- Value of `simEval` away from the embedded challenge index `jStar`. -/
theorem simEval_of_ne (v₀ : P.G₀.Carrier d) {jStar idx : ℕ} (hne : idx ≠ jStar)
    (ρ : ZMod (P.G₀.order d)) :
    simEval P d v₀ jStar idx ρ = ρ • P.G₀.generator d := by
  simp [simEval, hne]

/-- Project a simulation table to an ordinary random-oracle cache. -/
def projTable (v₀ : P.G₀.Carrier d) (jStar : ℕ) (t : SimTable P d) :
    List (List Bool × P.G₀.Carrier d) :=
  t.map fun e => (e.1, simEval P d v₀ jStar e.2.1 e.2.2)

/-- Projection of the empty simulation table is the empty cache. -/
theorem projTable_nil (v₀ : P.G₀.Carrier d) (jStar : ℕ) :
    projTable P d v₀ jStar [] = [] := by
  rfl

/-- Well-formedness of a simulation table: each prepended entry carries index equal to the tail
length and a fresh key absent from the tail. -/
def TableWf {α β : Type} [BEq α] : List (α × (ℕ × β)) → Prop
  | [] => True
  | (q, (idx, _)) :: tl => idx = tl.length ∧ tl.lookup q = none ∧ TableWf tl

/-- The empty table is well-formed. -/
theorem tableWf_nil {α β : Type} [BEq α] : TableWf ([] : List (α × (ℕ × β))) := by
  trivial

/-- Index (from the back, matching chronological first insertion) of key `q` in a cache list. -/
def firstIdx {β : Type} : List (List Bool × β) → List Bool → Option ℕ
  | [], _ => none
  | (k, _) :: tl, q => if q == k then some tl.length else firstIdx tl q

/-- Computable check whether any block message of `img` received index `jStar` in `table`. -/
def hasJStar (img : ImageGrid (List Bool)) (table : SimTable P d) (jStar : ℕ) : Bool :=
  (List.finRange img.height).any fun i =>
    (List.finRange img.width).any fun j =>
      match table.lookup (encodeBlockMsg (i.1 + 1) (j.1 + 1) (img.blocks i j)) with
      | some (idx, _) => idx == jStar
      | none => false

/-- Characterization of `hasJStar = true`. -/
theorem hasJStar_eq_true_iff (img : ImageGrid (List Bool)) (table : SimTable P d) (jStar : ℕ) :
    hasJStar P d img table jStar = true ↔
      ∃ (i : Fin img.height) (j : Fin img.width) (ρ : ZMod (P.G₀.order d)),
        table.lookup (encodeBlockMsg (i.1 + 1) (j.1 + 1) (img.blocks i j)) = some (jStar, ρ) := by
  simp only [hasJStar, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, h⟩
    cases hlook : table.lookup (encodeBlockMsg (i.1 + 1) (j.1 + 1) (img.blocks i j)) with
    | none => simp [hlook] at h
    | some p =>
      rcases p with ⟨idx, ρ⟩
      simp only [hlook, beq_iff_eq] at h
      subst h
      exact ⟨i, j, ρ, hlook⟩
  · rintro ⟨i, j, ρ, hlook⟩
    exact ⟨i, j, by simp [hlook]⟩

/-- Lookup on `projTable` is `Option.map` of `simEval` on `t.lookup`. -/
theorem lookup_projTable (v₀ : P.G₀.Carrier d) (jStar : ℕ)
    (t : SimTable P d) (q : List Bool) :
    (projTable P d v₀ jStar t).lookup q =
      (t.lookup q).map fun p => simEval P d v₀ jStar p.1 p.2 := by
  induction t with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, ⟨idx, ρ⟩⟩
    simp only [projTable, List.map_cons, List.lookup_cons]
    cases (q == k)
    · exact ih
    · rfl

/-- Every entry present in a well-formed table has index strictly smaller than the table length. -/
theorem TableWf.idx_lt_length {t : SimTable P d} (hwf : TableWf t)
    {q : List Bool} {idx : ℕ} {ρ : ZMod (P.G₀.order d)} (hlook : t.lookup q = some (idx, ρ)) :
    idx < t.length := by
  induction t with
  | nil => simp at hlook
  | cons hd tl ih =>
    rcases hd with ⟨k, ⟨i, r⟩⟩
    obtain ⟨hi, _, htl⟩ := hwf
    simp only [List.lookup_cons] at hlook
    cases hbeq : (q == k)
    · simp only [hbeq] at hlook
      exact Nat.lt_succ_of_lt (ih htl hlook)
    · simp only [hbeq, Option.some.injEq, Prod.mk.injEq] at hlook
      obtain ⟨rfl, _⟩ := hlook
      rw [hi]
      exact Nat.lt_succ_self _

/-- In a well-formed table, distinct keys carry distinct chronological indices. -/
theorem TableWf.key_inj {t : SimTable P d} (hwf : TableWf t)
    {q₁ q₂ : List Bool} {idx : ℕ} {ρ₁ ρ₂ : ZMod (P.G₀.order d)}
    (h₁ : t.lookup q₁ = some (idx, ρ₁)) (h₂ : t.lookup q₂ = some (idx, ρ₂)) :
    q₁ = q₂ := by
  induction t with
  | nil => simp at h₁
  | cons hd tl ih =>
    rcases hd with ⟨k, ⟨i, r⟩⟩
    obtain ⟨hi, _, htl⟩ := hwf
    simp only [List.lookup_cons] at h₁ h₂
    cases hbeq₁ : (q₁ == k) <;> cases hbeq₂ : (q₂ == k)
    · simp only [hbeq₁] at h₁; simp only [hbeq₂] at h₂
      exact ih htl h₁ h₂
    · simp only [hbeq₁] at h₁; simp only [hbeq₂, Option.some.injEq, Prod.mk.injEq] at h₂
      obtain ⟨rfl, _⟩ := h₂
      have hlt := TableWf.idx_lt_length P d htl h₁
      omega
    · simp only [hbeq₁, Option.some.injEq, Prod.mk.injEq] at h₁; simp only [hbeq₂] at h₂
      obtain ⟨rfl, _⟩ := h₁
      have hlt := TableWf.idx_lt_length P d htl h₂
      omega
    · exact (beq_iff_eq.mp hbeq₁).trans (beq_iff_eq.mp hbeq₂).symm

/-- `firstIdx` on `projTable` recovers the exact table index stored in a well-formed `SimTable`. -/
theorem firstIdx_projTable {v₀ : P.G₀.Carrier d} {jStar : ℕ} {t : SimTable P d}
    (hwf : TableWf t) {q : List Bool} {idx : ℕ} {ρ : ZMod (P.G₀.order d)}
    (hlook : t.lookup q = some (idx, ρ)) :
    firstIdx (projTable P d v₀ jStar t) q = some idx := by
  induction t with
  | nil => simp at hlook
  | cons hd tl ih =>
    rcases hd with ⟨k, ⟨i, r⟩⟩
    obtain ⟨hi, _, htl⟩ := hwf
    simp only [projTable, List.map_cons, firstIdx]
    simp only [List.lookup_cons] at hlook
    cases hbeq : (q == k)
    · simp only [hbeq] at hlook ⊢
      exact ih htl hlook
    · simp only [hbeq, Option.some.injEq, Prod.mk.injEq] at hlook
      simp only [↓reduceIte, List.length_map, ← hi, hlook.1]

/-- Any key found by `List.lookup` in a cache `c` has a valid `firstIdx` below `c.length`. -/
theorem exists_firstIdx_of_lookup_eq_some {β : Type} {c : List (List Bool × β)}
    {m : List Bool} {v : β} (h : c.lookup m = some v) :
    ∃ idx < c.length, firstIdx c m = some idx := by
  induction c with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨k, w⟩
    simp only [List.lookup_cons, firstIdx] at h ⊢
    cases hbeq : (m == k)
    · simp only [hbeq] at h ⊢
      obtain ⟨idx, hlt, hidx⟩ := ih h
      exact ⟨idx, Nat.lt_succ_of_lt hlt, hidx⟩
    · simp only [↓reduceIte]
      exact ⟨tl.length, Nat.lt_succ_self _, rfl⟩

/-- Online Co-CDH random oracle (`ProbComp` version) embedding `v₀` at first-query index `jStar`.
-/
noncomputable def simOracleProb (v₀ : P.G₀.Carrier d) (jStar : ℕ) (q : List Bool) :
    StateT (SimTable P d) ProbComp (P.G₀.Carrier d) :=
  fun table =>
    match table.lookup q with
    | some (idx, ρ) => pure (simEval P d v₀ jStar idx ρ, table)
    | none => do
      let ρ ← ProbComp.uniform (ZMod (P.G₀.order d))
      let idx := table.length
      return (simEval P d v₀ jStar idx ρ, (q, (idx, ρ)) :: table)

/-- Online Co-CDH random oracle (`PMF` version) matching `simOracleProb`. -/
noncomputable def simOracle (v₀ : P.G₀.Carrier d) (jStar : ℕ) (q : List Bool) :
    StateT (SimTable P d) PMF (P.G₀.Carrier d) :=
  fun table =>
    match table.lookup q with
    | some (idx, ρ) => PMF.pure (simEval P d v₀ jStar idx ρ, table)
    | none =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun ρ =>
        let idx := table.length
        PMF.pure (simEval P d v₀ jStar idx ρ, (q, (idx, ρ)) :: table)

/-- `ProbComp.eval` of `simOracleProb` equals `simOracle`. -/
theorem eval_simOracleProb (v₀ : P.G₀.Carrier d) (jStar : ℕ) (q : List Bool)
    (t : SimTable P d) :
    ProbComp.eval ((simOracleProb P d v₀ jStar q).run t) =
      (simOracle P d v₀ jStar q).run t := by
  change ProbComp.eval (match t.lookup q with
    | some (idx, ρ) => pure (simEval P d v₀ jStar idx ρ, t)
    | none => do
      let ρ ← ProbComp.uniform (ZMod (P.G₀.order d))
      let idx := t.length
      return (simEval P d v₀ jStar idx ρ, (q, (idx, ρ)) :: t)) =
    match t.lookup q with
    | some (idx, ρ) => PMF.pure (simEval P d v₀ jStar idx ρ, t)
    | none =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun ρ =>
        let idx := t.length
        PMF.pure (simEval P d v₀ jStar idx ρ, (q, (idx, ρ)) :: t)
  cases t.lookup q with
  | some p => simp only [ProbComp.eval_pure]
  | none =>
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- `ProbComp.eval` of interpreting any RO program against `simOracleProb` equals `simOracle`. -/
theorem eval_interpret_simOracleProb {α : Type} (v₀ : P.G₀.Carrier d) (jStar : ℕ)
    (prog : OracleComp (fun _ : List Bool => P.G₀.Carrier d) α) (t : SimTable P d) :
    ProbComp.eval ((OracleComp.interpret (simOracleProb P d v₀ jStar) prog).run t) =
      (OracleComp.interpret (simOracle P d v₀ jStar) prog).run t := by
  induction prog using OracleComp.induction generalizing t with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure,
      PMF.monad_pure_eq_pure]
  | query_bind q cont ih =>
    change ProbComp.eval ((OracleComp.interpret (simOracleProb P d v₀ jStar)
      (OracleComp.query q >>= cont)).run t) =
      (OracleComp.interpret (simOracle P d v₀ jStar)
        (OracleComp.query q >>= cont)).run t
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      ProbComp.eval_bind, eval_simOracleProb, PMF.monad_bind_eq_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨h, t'⟩ _ => ih h t'

/-- Support characterization of `simOracle`: preserves `TableWf` and previous lookups, and records
the returned digest. -/
theorem mem_support_simOracle {v₀ : P.G₀.Carrier d} {jStar : ℕ} {q : List Bool}
    {t : SimTable P d} {res : P.G₀.Carrier d × SimTable P d}
    (hres : res ∈ ((simOracle P d v₀ jStar q).run t).support) :
    (TableWf t → TableWf res.2) ∧
    (∀ q' v, t.lookup q' = some v → res.2.lookup q' = some v) ∧
    (∃ idx ρ, res.2.lookup q = some (idx, ρ) ∧ res.1 = simEval P d v₀ jStar idx ρ) := by
  change res ∈ (match t.lookup q with
    | some (idx, ρ) => PMF.pure (simEval P d v₀ jStar idx ρ, t)
    | none =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun ρ =>
        let idx := t.length
        PMF.pure (simEval P d v₀ jStar idx ρ, (q, (idx, ρ)) :: t)).support at hres
  cases hq : t.lookup q with
  | some p =>
    rcases p with ⟨idx, ρ⟩
    rw [hq, PMF.mem_support_pure_iff] at hres
    subst hres
    exact ⟨id, fun _ _ h => h, idx, ρ, hq, rfl⟩
  | none =>
    rw [hq, PMF.mem_support_bind_iff] at hres
    obtain ⟨ρ, _, hmem⟩ := hres
    rw [PMF.mem_support_pure_iff] at hmem
    subst hmem
    refine ⟨fun hwf => ⟨rfl, hq, hwf⟩, fun q' v hq' => ?_, t.length, ρ, ?_, rfl⟩
    · have hne : q' ≠ q := fun heq => by simp [heq, hq] at hq'
      simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, hq']
    · simp only [List.lookup_cons, beq_self_eq_true]

/-- Any program interpreted under `simOracle` preserves `TableWf` and previously cached lookups. -/
theorem mem_support_interpret_simOracle {α : Type} {v₀ : P.G₀.Carrier d} {jStar : ℕ}
    {prog : OracleComp (fun _ : List Bool => P.G₀.Carrier d) α}
    {t : SimTable P d} {res : α × SimTable P d}
    (hres : res ∈ ((OracleComp.interpret (simOracle P d v₀ jStar) prog).run t).support) :
    (TableWf t → TableWf res.2) ∧
    (∀ q' v, t.lookup q' = some v → res.2.lookup q' = some v) := by
  induction prog using OracleComp.induction generalizing t with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hres
    subst hres
    exact ⟨id, fun _ _ h => h⟩
  | query_bind q cont ih =>
    change res ∈ ((OracleComp.interpret (simOracle P d v₀ jStar)
      (OracleComp.query q >>= cont)).run t).support at hres
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hres
    obtain ⟨⟨h, t₁⟩, h₁, h₂⟩ := hres
    have ⟨hwf₁, hpres₁, _⟩ := mem_support_simOracle P d h₁
    have ⟨hwf₂, hpres₂⟩ := ih h h₂
    exact ⟨fun hwf => hwf₂ (hwf₁ hwf), fun q' v hq => hpres₂ q' v (hpres₁ q' v hq)⟩

/-- Online Co-CDH reduction handler (`ProbComp` version) answering signing and RO queries given
challenge `(u₀, u₁, v₀)` and guessed indices `(lStar, jStar)`. -/
noncomputable def realCoCdhHandlerProb
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) (lStar jStar : ℕ) :
    (q : ImageGrid (List Bool) ⊕ List Bool) →
      StateT (SimState P d) ProbComp (CroppableSpec P d BaseSig q)
  | .inl img => fun st =>
    if st.2.1.length = lStar then do
      let sPrime ← base.sign K (encodeHeaderMsg img.width img.height (P.G₁.encode d u₁))
      let res ← (OracleComp.interpret (simOracleProb P d v₀ jStar)
        (romHashMatrix P d img.blocks)).run st.1
      let hit := hasJStar P d img res.2 jStar
      let fullSig : FullSignature P d BaseSig img.height img.width := {
        ephemeralPk := u₁
        headerSig := sPrime
        blockSigs := Matrix.of fun i j =>
          match res.2.lookup (encodeBlockMsg (i.1 + 1) (j.1 + 1) (img.blocks i j)) with
          | some (idx, ρ) => if idx = jStar then 0 else ρ • u₀
          | none => 0
      }
      return (fullSig, (res.2, (img, u₁) :: st.2.1, st.2.2 || hit))
    else do
      let k ← ProbComp.uniform (ZMod (P.G₀.order d))ˣ
      let pk := (k : ZMod (P.G₀.order d)) • P.G₁.generator d
      let sPrime ← base.sign K (encodeHeaderMsg img.width img.height (P.G₁.encode d pk))
      let res ← (OracleComp.interpret (simOracleProb P d v₀ jStar)
        (romSignBlocks P d (k : ZMod (P.G₀.order d)) sPrime img.blocks)).run st.1
      return (res.1, (res.2, (img, res.1.ephemeralPk) :: st.2.1, st.2.2))
  | .inr x => fun st => do
    let res ← (simOracleProb P d v₀ jStar x).run st.1
    return (res.1, (res.2, st.2.1, st.2.2))

/-- Online Co-CDH reduction handler (`PMF` version) matching `realCoCdhHandlerProb`. -/
noncomputable def realCoCdhHandler
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) (lStar jStar : ℕ) :
    (q : ImageGrid (List Bool) ⊕ List Bool) →
      StateT (SimState P d) PMF (CroppableSpec P d BaseSig q)
  | .inl img => fun st =>
    if st.2.1.length = lStar then
      (ProbComp.eval (base.sign K (encodeHeaderMsg img.width img.height
        (P.G₁.encode d u₁)))).bind fun sPrime =>
        ((OracleComp.interpret (simOracle P d v₀ jStar)
          (romHashMatrix P d img.blocks)).run st.1).bind fun res =>
          let hit := hasJStar P d img res.2 jStar
          let fullSig : FullSignature P d BaseSig img.height img.width := {
            ephemeralPk := u₁
            headerSig := sPrime
            blockSigs := Matrix.of fun i j =>
              match res.2.lookup (encodeBlockMsg (i.1 + 1) (j.1 + 1) (img.blocks i j)) with
              | some (idx, ρ) => if idx = jStar then 0 else ρ • u₀
              | none => 0
          }
          PMF.pure (fullSig, (res.2, (img, u₁) :: st.2.1, st.2.2 || hit))
    else
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun k =>
        let pk := (k : ZMod (P.G₀.order d)) • P.G₁.generator d
        (ProbComp.eval (base.sign K (encodeHeaderMsg img.width img.height
          (P.G₁.encode d pk)))).bind fun sPrime =>
          ((OracleComp.interpret (simOracle P d v₀ jStar)
            (romSignBlocks P d (k : ZMod (P.G₀.order d)) sPrime img.blocks)).run st.1).bind
              fun res =>
                PMF.pure (res.1, (res.2, (img, res.1.ephemeralPk) :: st.2.1, st.2.2))
  | .inr x => fun st =>
    ((simOracle P d v₀ jStar x).run st.1).bind fun res =>
      PMF.pure (res.1, (res.2, st.2.1, st.2.2))

/-- `ProbComp.eval` of `realCoCdhHandlerProb` equals `realCoCdhHandler`. -/
theorem eval_realCoCdhHandlerProb
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) (lStar jStar : ℕ)
    (q : ImageGrid (List Bool) ⊕ List Bool) (st : SimState P d) :
    ProbComp.eval ((realCoCdhHandlerProb P d base K u₀ u₁ v₀ lStar jStar q).run st) =
      (realCoCdhHandler P d base K u₀ u₁ v₀ lStar jStar q).run st := by
  cases q with
  | inl img =>
    change ProbComp.eval (if st.2.1.length = lStar then _ else _) =
      if st.2.1.length = lStar then _ else _
    split_ifs with hlen
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure, eval_interpret_simOracleProb]
    · simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        eval_interpret_simOracleProb]
  | inr x =>
    change ProbComp.eval (do
        let res ← (simOracleProb P d v₀ jStar x).run st.1
        return (res.1, (res.2, st.2.1, st.2.2))) = _
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, eval_simOracleProb]
    rfl

/-- `ProbComp.eval` of interpreting a forger under `realCoCdhHandlerProb` equals
`realCoCdhHandler`. -/
theorem eval_interpret_realCoCdhHandlerProb {α : Type}
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) (lStar jStar : ℕ)
    (prog : OracleComp (CroppableSpec P d BaseSig) α) (st : SimState P d) :
    ProbComp.eval ((OracleComp.interpret
      (realCoCdhHandlerProb P d base K u₀ u₁ v₀ lStar jStar) prog).run st) =
      (OracleComp.interpret
        (realCoCdhHandler P d base K u₀ u₁ v₀ lStar jStar) prog).run st := by
  induction prog using OracleComp.induction generalizing st with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure,
      PMF.monad_pure_eq_pure]
  | query_bind q cont ih =>
    change ProbComp.eval ((OracleComp.interpret
      (realCoCdhHandlerProb P d base K u₀ u₁ v₀ lStar jStar)
        (OracleComp.query q >>= cont)).run st) =
      (OracleComp.interpret
        (realCoCdhHandler P d base K u₀ u₁ v₀ lStar jStar)
          (OracleComp.query q >>= cont)).run st
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      ProbComp.eval_bind, eval_realCoCdhHandlerProb, PMF.monad_bind_eq_bind]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨r, st'⟩ _ => ih r st'

/-- Idealized twin of `realCoCdhHandler` knowing the secret scalar `α : (ZMod r)ˣ`: tracks the
exact same `SimTable` and `aborted` flag, but always produces honest `α • hashes i j` block
signatures at query `lStar`. -/
noncomputable def idealSimHandler
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (α : (ZMod (P.G₀.order d))ˣ) (β : ZMod (P.G₀.order d)) (lStar jStar : ℕ) :
    (q : ImageGrid (List Bool) ⊕ List Bool) →
      StateT (SimState P d) PMF (CroppableSpec P d BaseSig q)
  | .inl img => fun st =>
    let v₀ := β • P.G₀.generator d
    if st.2.1.length = lStar then
      let u₁ := (α : ZMod (P.G₀.order d)) • P.G₁.generator d
      (ProbComp.eval (base.sign K (encodeHeaderMsg img.width img.height
        (P.G₁.encode d u₁)))).bind fun sPrime =>
        ((OracleComp.interpret (simOracle P d v₀ jStar)
          (romHashMatrix P d img.blocks)).run st.1).bind fun res =>
          let hit := hasJStar P d img res.2 jStar
          let fullSig : FullSignature P d BaseSig img.height img.width := {
            ephemeralPk := u₁
            headerSig := sPrime
            blockSigs := Matrix.of fun i j => (α : ZMod (P.G₀.order d)) • res.1 i j
          }
          PMF.pure (fullSig, (res.2, (img, u₁) :: st.2.1, st.2.2 || hit))
    else
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun k =>
        let pk := (k : ZMod (P.G₀.order d)) • P.G₁.generator d
        (ProbComp.eval (base.sign K (encodeHeaderMsg img.width img.height
          (P.G₁.encode d pk)))).bind fun sPrime =>
          ((OracleComp.interpret (simOracle P d v₀ jStar)
            (romSignBlocks P d (k : ZMod (P.G₀.order d)) sPrime img.blocks)).run st.1).bind
              fun res =>
                PMF.pure (res.1, (res.2, (img, res.1.ephemeralPk) :: st.2.1, st.2.2))
  | .inr x => fun st =>
    ((simOracle P d (β • P.G₀.generator d) jStar x).run st.1).bind fun res =>
      PMF.pure (res.1, (res.2, st.2.1, st.2.2))

private theorem realCoCdhHandler_inl_of_eq
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) (lStar jStar : ℕ)
    (img : ImageGrid (List Bool)) (st : SimState P d) (hlen : st.2.1.length = lStar) :
    (realCoCdhHandler P d base K u₀ u₁ v₀ lStar jStar (.inl img)).run st =
      (ProbComp.eval (base.sign K (encodeHeaderMsg img.width img.height
        (P.G₁.encode d u₁)))).bind fun sPrime =>
        ((OracleComp.interpret (simOracle P d v₀ jStar)
          (romHashMatrix P d img.blocks)).run st.1).bind fun p =>
          let fullSig : FullSignature P d BaseSig img.height img.width := {
            ephemeralPk := u₁
            headerSig := sPrime
            blockSigs := Matrix.of fun i j =>
              match p.2.lookup (encodeBlockMsg (i.1 + 1) (j.1 + 1) (img.blocks i j)) with
              | some (idx, ρ) => if idx = jStar then 0 else ρ • u₀
              | none => 0
          }
          PMF.pure (fullSig, (p.2, (img, u₁) :: st.2.1,
            st.2.2 || hasJStar P d img p.2 jStar)) := by
  change (if st.2.1.length = lStar then _ else _) = _
  simp only [hlen, ↓reduceIte]

private theorem realCoCdhHandler_inl_of_ne
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) (lStar jStar : ℕ)
    (img : ImageGrid (List Bool)) (st : SimState P d) (hlen : st.2.1.length ≠ lStar) :
    (realCoCdhHandler P d base K u₀ u₁ v₀ lStar jStar (.inl img)).run st =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun k =>
        let pk := (k : ZMod (P.G₀.order d)) • P.G₁.generator d
        (ProbComp.eval (base.sign K (encodeHeaderMsg img.width img.height
          (P.G₁.encode d pk)))).bind fun sPrime =>
          ((OracleComp.interpret (simOracle P d v₀ jStar)
            (romSignBlocks P d (k : ZMod (P.G₀.order d)) sPrime img.blocks)).run st.1).bind
              fun p => PMF.pure (p.1, (p.2, (img, p.1.ephemeralPk) :: st.2.1, st.2.2)) := by
  change (if st.2.1.length = lStar then _ else _) = _
  simp only [hlen, ↓reduceIte]

private theorem idealSimHandler_inl_of_eq
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (α : (ZMod (P.G₀.order d))ˣ) (β : ZMod (P.G₀.order d)) (lStar jStar : ℕ)
    (img : ImageGrid (List Bool)) (st : SimState P d) (hlen : st.2.1.length = lStar) :
    (idealSimHandler P d base K α β lStar jStar (.inl img)).run st =
      let u₁ := (α : ZMod (P.G₀.order d)) • P.G₁.generator d
      (ProbComp.eval (base.sign K (encodeHeaderMsg img.width img.height
        (P.G₁.encode d u₁)))).bind fun sPrime =>
        ((OracleComp.interpret (simOracle P d (β • P.G₀.generator d) jStar)
          (romHashMatrix P d img.blocks)).run st.1).bind fun p =>
          PMF.pure ({ ephemeralPk := u₁
                      headerSig := sPrime
                      blockSigs := Matrix.of fun i j =>
                        (α : ZMod (P.G₀.order d)) • p.1 i j },
            (p.2, (img, u₁) :: st.2.1, st.2.2 || hasJStar P d img p.2 jStar)) := by
  change (if st.2.1.length = lStar then _ else _) = _
  simp only [hlen, ↓reduceIte]

private theorem idealSimHandler_inl_of_ne
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (α : (ZMod (P.G₀.order d))ˣ) (β : ZMod (P.G₀.order d)) (lStar jStar : ℕ)
    (img : ImageGrid (List Bool)) (st : SimState P d) (hlen : st.2.1.length ≠ lStar) :
    (idealSimHandler P d base K α β lStar jStar (.inl img)).run st =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun k =>
        let pk := (k : ZMod (P.G₀.order d)) • P.G₁.generator d
        (ProbComp.eval (base.sign K (encodeHeaderMsg img.width img.height
          (P.G₁.encode d pk)))).bind fun sPrime =>
          ((OracleComp.interpret (simOracle P d (β • P.G₀.generator d) jStar)
            (romSignBlocks P d (k : ZMod (P.G₀.order d)) sPrime img.blocks)).run st.1).bind
              fun p => PMF.pure (p.1, (p.2, (img, p.1.ephemeralPk) :: st.2.1, st.2.2)) := by
  change (if st.2.1.length = lStar then _ else _) = _
  simp only [hlen, ↓reduceIte]

private theorem aborted_mono_realCoCdh {γ : Type}
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) (lStar jStar : ℕ)
    (prog : OracleComp (CroppableSpec P d BaseSig) γ)
    {st : SimState P d} {res : γ × SimState P d}
    (hres : res ∈ ((OracleComp.interpret
      (realCoCdhHandler P d base K u₀ u₁ v₀ lStar jStar) prog).run st).support)
    (hab : st.2.2 = true) :
    res.2.2.2 = true := by
  induction prog using OracleComp.induction generalizing st with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hres
    exact hres ▸ hab
  | query_bind q cont ih =>
    change res ∈ ((OracleComp.interpret
      (realCoCdhHandler P d base K u₀ u₁ v₀ lStar jStar)
        (OracleComp.query q >>= cont)).run st).support at hres
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hres
    obtain ⟨⟨r, st₁⟩, h₁, h₂⟩ := hres
    have hab₁ : st₁.2.2 = true := by
      cases q with
      | inr x =>
        change (r, st₁) ∈ (((simOracle P d v₀ jStar x).run st.1).bind fun p =>
          PMF.pure (p.1, (p.2, st.2.1, st.2.2))).support at h₁
        simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h₁
        obtain ⟨_, _, hEq⟩ := h₁
        have := congrArg (fun p => p.2.2.2) hEq
        simpa [hab] using this.symm
      | inl img =>
        by_cases hlen : st.2.1.length = lStar
        · rw [realCoCdhHandler_inl_of_eq P d base K u₀ u₁ v₀ lStar jStar img st hlen] at h₁
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h₁
          obtain ⟨_, _, _, _, hEq⟩ := h₁
          have := congrArg (fun p => p.2.2.2) hEq
          simpa [hab] using this.symm
        · rw [realCoCdhHandler_inl_of_ne P d base K u₀ u₁ v₀ lStar jStar img st hlen] at h₁
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h₁
          obtain ⟨_, _, _, _, _, _, hEq⟩ := h₁
          have := congrArg (fun p => p.2.2.2) hEq
          simpa [hab] using this.symm
    exact ih r h₂ hab₁

private theorem aborted_mono_idealSim {γ : Type}
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (α : (ZMod (P.G₀.order d))ˣ) (β : ZMod (P.G₀.order d)) (lStar jStar : ℕ)
    (prog : OracleComp (CroppableSpec P d BaseSig) γ)
    {st : SimState P d} {res : γ × SimState P d}
    (hres : res ∈ ((OracleComp.interpret
      (idealSimHandler P d base K α β lStar jStar) prog).run st).support)
    (hab : st.2.2 = true) :
    res.2.2.2 = true := by
  induction prog using OracleComp.induction generalizing st with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hres
    exact hres ▸ hab
  | query_bind q cont ih =>
    change res ∈ ((OracleComp.interpret
      (idealSimHandler P d base K α β lStar jStar)
        (OracleComp.query q >>= cont)).run st).support at hres
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hres
    obtain ⟨⟨r, st₁⟩, h₁, h₂⟩ := hres
    have hab₁ : st₁.2.2 = true := by
      cases q with
      | inr x =>
        change (r, st₁) ∈ (((simOracle P d (β • P.G₀.generator d) jStar x).run st.1).bind fun p =>
          PMF.pure (p.1, (p.2, st.2.1, st.2.2))).support at h₁
        simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h₁
        obtain ⟨_, _, hEq⟩ := h₁
        have := congrArg (fun p => p.2.2.2) hEq
        simpa [hab] using this.symm
      | inl img =>
        by_cases hlen : st.2.1.length = lStar
        · rw [idealSimHandler_inl_of_eq P d base K α β lStar jStar img st hlen] at h₁
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h₁
          obtain ⟨_, _, _, _, hEq⟩ := h₁
          have := congrArg (fun p => p.2.2.2) hEq
          simpa [hab] using this.symm
        · rw [idealSimHandler_inl_of_ne P d base K α β lStar jStar img st hlen] at h₁
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h₁
          obtain ⟨_, _, _, _, _, _, hEq⟩ := h₁
          have := congrArg (fun p => p.2.2.2) hEq
          simpa [hab] using this.symm
    exact ih r h₂ hab₁

/-- **Step B (Identical-until-abort pointwise PMF equality)**: on any non-aborting output
(`x.2.2.2 = false`), `realCoCdhHandler` on `(α • P₁, α • P₂, β • P₁)` and `idealSimHandler` assign
identical probability mass. -/
theorem realCoCdh_eq_idealSim_of_not_aborted {γ : Type}
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (α : (ZMod (P.G₀.order d))ˣ) (β : ZMod (P.G₀.order d)) (lStar jStar : ℕ)
    (prog : OracleComp (CroppableSpec P d BaseSig) γ)
    (table : SimTable P d) (hwf : TableWf table)
    (signed : List (ImageGrid (List Bool) × P.G₁.Carrier d)) (aborted : Bool)
    (x : γ × SimState P d) (hx : x.2.2.2 = false) :
    ((OracleComp.interpret
      (realCoCdhHandler P d base K ((α : ZMod (P.G₀.order d)) • P.G₀.generator d)
        ((α : ZMod (P.G₀.order d)) • P.G₁.generator d)
        (β • P.G₀.generator d) lStar jStar) prog).run (table, signed, aborted)) x =
    ((OracleComp.interpret
      (idealSimHandler P d base K α β lStar jStar) prog).run (table, signed, aborted)) x := by
  induction prog using OracleComp.induction generalizing table signed aborted with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure]
  | query_bind q cont ih =>
    change ((OracleComp.interpret
      (realCoCdhHandler P d base K ((α : ZMod (P.G₀.order d)) • P.G₀.generator d)
        ((α : ZMod (P.G₀.order d)) • P.G₁.generator d)
        (β • P.G₀.generator d) lStar jStar) (OracleComp.query q >>= cont)).run
          (table, signed, aborted)) x =
      ((OracleComp.interpret
        (idealSimHandler P d base K α β lStar jStar) (OracleComp.query q >>= cont)).run
          (table, signed, aborted)) x
    cases aborted with
    | true =>
      have h0 : x ∉ ((OracleComp.interpret
          (realCoCdhHandler P d base K ((α : ZMod (P.G₀.order d)) • P.G₀.generator d)
            ((α : ZMod (P.G₀.order d)) • P.G₁.generator d)
            (β • P.G₀.generator d) lStar jStar) (OracleComp.query q >>= cont)).run
              (table, signed, true)).support :=
        fun hm => by
          have := aborted_mono_realCoCdh P d base K _ _ _ lStar jStar _ hm rfl
          simp [hx] at this
      have h1 : x ∉ ((OracleComp.interpret
          (idealSimHandler P d base K α β lStar jStar) (OracleComp.query q >>= cont)).run
            (table, signed, true)).support :=
        fun hm => by
          have := aborted_mono_idealSim P d base K α β lStar jStar _ hm rfl
          simp [hx] at this
      rw [PMF.mem_support_iff, not_not] at h0 h1
      rw [h0, h1]
    | false =>
      cases q with
      | inr xq =>
        have hr1 : (realCoCdhHandler P d base K ((α : ZMod (P.G₀.order d)) • P.G₀.generator d)
            ((α : ZMod (P.G₀.order d)) • P.G₁.generator d)
            (β • P.G₀.generator d) lStar jStar (.inr xq)).run (table, signed, false) =
            ((simOracle P d (β • P.G₀.generator d) jStar xq).run table).bind fun res =>
              PMF.pure (res.1, (res.2, signed, false)) := rfl
        have hr2 : (idealSimHandler P d base K α β lStar jStar (.inr xq)).run
            (table, signed, false) =
            ((simOracle P d (β • P.G₀.generator d) jStar xq).run table).bind fun res =>
              PMF.pure (res.1, (res.2, signed, false)) := rfl
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
          hr1, hr2, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_bind]
        rw [PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun res => ?_
        by_cases hmem : res ∈ ((simOracle P d (β • P.G₀.generator d) jStar xq).run table).support
        · have hwf' := (mem_support_simOracle P d hmem).1 hwf
          rw [ih res.1 res.2 hwf' signed false]
        · rw [PMF.mem_support_iff, not_not] at hmem
          simp [hmem]
      | inl img =>
        by_cases hlen : signed.length = lStar
        · have hr1 := realCoCdhHandler_inl_of_eq P d base K
            ((α : ZMod (P.G₀.order d)) • P.G₀.generator d)
            ((α : ZMod (P.G₀.order d)) • P.G₁.generator d)
            (β • P.G₀.generator d) lStar jStar img (table, signed, false) hlen
          have hr2 := idealSimHandler_inl_of_eq P d base K α β lStar jStar img
            (table, signed, false) hlen
          simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
            hr1, hr2, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_bind, Bool.false_or]
          rw [PMF.bind_apply, PMF.bind_apply]
          refine tsum_congr fun sPrime => congrArg (_ * ·) ?_
          rw [PMF.bind_apply, PMF.bind_apply]
          refine tsum_congr fun res => ?_
          by_cases hmem : res ∈ ((OracleComp.interpret
              (simOracle P d (β • P.G₀.generator d) jStar)
                (romHashMatrix P d img.blocks)).run table).support
          · congr 1
            let sig₁ : FullSignature P d BaseSig img.height img.width := {
              ephemeralPk := (α : ZMod (P.G₀.order d)) • P.G₁.generator d
              headerSig := sPrime
              blockSigs := Matrix.of fun i j =>
                match res.2.lookup (encodeBlockMsg (i.1 + 1) (j.1 + 1) (img.blocks i j)) with
                | some (idx, ρ) =>
                    if idx = jStar then 0
                    else ρ • ((α : ZMod (P.G₀.order d)) • P.G₀.generator d)
                | none => 0
            }
            let sig₂ : FullSignature P d BaseSig img.height img.width := {
              ephemeralPk := (α : ZMod (P.G₀.order d)) • P.G₁.generator d
              headerSig := sPrime
              blockSigs := Matrix.of fun i j => (α : ZMod (P.G₀.order d)) • res.1 i j
            }
            by_cases hhit : hasJStar P d img res.2 jStar = true
            · simp only [hhit]
              have h0 : x ∉ ((OracleComp.interpret
                  (realCoCdhHandler P d base K ((α : ZMod (P.G₀.order d)) • P.G₀.generator d)
                    ((α : ZMod (P.G₀.order d)) • P.G₁.generator d)
                    (β • P.G₀.generator d) lStar jStar) (cont sig₁)).run
                      (res.2, (img, (α : ZMod (P.G₀.order d)) • P.G₁.generator d) :: signed,
                        true)).support :=
                fun hm => by
                  have := aborted_mono_realCoCdh P d base K _ _ _ lStar jStar (cont sig₁) hm rfl
                  simp [hx] at this
              have h1 : x ∉ ((OracleComp.interpret
                  (idealSimHandler P d base K α β lStar jStar) (cont sig₂)).run
                    (res.2, (img, (α : ZMod (P.G₀.order d)) • P.G₁.generator d) :: signed,
                      true)).support :=
                fun hm => by
                  have := aborted_mono_idealSim P d base K α β lStar jStar (cont sig₂) hm rfl
                  simp [hx] at this
              rw [PMF.mem_support_iff, not_not] at h0 h1
              rw [h0, h1]
            · have hhitF : hasJStar P d img res.2 jStar = false :=
                Bool.eq_false_iff.mpr hhit
              simp only [hhitF]
              have hwf' := (mem_support_interpret_simOracle P d hmem).1 hwf
              have hmat := (mem_support_romHashMatrix P d
                (simOracle P d (β • P.G₀.generator d) jStar)
                (fun t q => (t.lookup q).map fun p =>
                  simEval P d (β • P.G₀.generator d) jStar p.1 p.2)
                (fun _ t _ q' _ hr hl => by
                  cases hl' : t.lookup q' with
                  | none => simp [hl'] at hl
                  | some v =>
                    obtain ⟨_, hpres, _⟩ := mem_support_simOracle P d hr
                    rw [hpres q' v hl']
                    simpa [hl'] using hl)
                (fun _ _ _ hr => by
                  obtain ⟨_, _, idx, ρ, hl, he⟩ := mem_support_simOracle P d hr
                  simp [hl, he])
                img.blocks hmem).2
              have hsigEq : sig₁ = sig₂ := by
                simp only [sig₁, sig₂]
                congr 1
                ext i j
                simp only [Matrix.of_apply]
                have hlook := hmat i j
                cases hq : res.2.lookup (encodeBlockMsg (i.1 + 1) (j.1 + 1) (img.blocks i j)) with
                | none => simp [hq] at hlook
                | some p =>
                  rcases p with ⟨idx, ρ⟩
                  have hne : idx ≠ jStar := by
                    intro heq
                    rw [heq] at hq
                    exact hhit ((hasJStar_eq_true_iff P d img res.2 jStar).mpr ⟨i, j, ρ, hq⟩)
                  simp only [hq, Option.map_some, Option.some.injEq] at hlook
                  simp only [hne, ↓reduceIte, ← hlook, simEval, smul_smul, mul_comm]
              have hgoal :
                  ((OracleComp.interpret
                    (realCoCdhHandler P d base K ((α : ZMod (P.G₀.order d)) • P.G₀.generator d)
                      ((α : ZMod (P.G₀.order d)) • P.G₁.generator d)
                      (β • P.G₀.generator d) lStar jStar) (cont sig₁)).run
                    (res.2, (img, (α : ZMod (P.G₀.order d)) • P.G₁.generator d) :: signed,
                      false)) x =
                  ((OracleComp.interpret (idealSimHandler P d base K α β lStar jStar)
                    (cont sig₂)).run
                    (res.2, (img, (α : ZMod (P.G₀.order d)) • P.G₁.generator d) :: signed,
                      false)) x := by
                rw [hsigEq]
                exact ih sig₂ res.2 hwf' _ false
              exact hgoal
          · rw [PMF.mem_support_iff, not_not] at hmem
            simp [hmem]
        · have hr1 := realCoCdhHandler_inl_of_ne P d base K
            ((α : ZMod (P.G₀.order d)) • P.G₀.generator d)
            ((α : ZMod (P.G₀.order d)) • P.G₁.generator d)
            (β • P.G₀.generator d) lStar jStar img (table, signed, false) hlen
          have hr2 := idealSimHandler_inl_of_ne P d base K α β lStar jStar img
            (table, signed, false) hlen
          simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
            hr1, hr2, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_bind]
          rw [PMF.bind_apply, PMF.bind_apply]
          refine tsum_congr fun k => congrArg (_ * ·) ?_
          rw [PMF.bind_apply, PMF.bind_apply]
          refine tsum_congr fun sPrime => congrArg (_ * ·) ?_
          rw [PMF.bind_apply, PMF.bind_apply]
          refine tsum_congr fun res => ?_
          by_cases hmem : res ∈ ((OracleComp.interpret
              (simOracle P d (β • P.G₀.generator d) jStar)
                (romSignBlocks P d (k : ZMod (P.G₀.order d)) sPrime img.blocks)).run table).support
          · have hwf' := (mem_support_interpret_simOracle P d hmem).1 hwf
            rw [ih res.1 res.2 hwf' ((img, res.1.ephemeralPk) :: signed) false]
          · rw [PMF.mem_support_iff, not_not] at hmem
            simp [hmem]

/-- Three-part invariant maintained across `idealSimHandler`:
1. `TableWf st.1`,
2. Chronological signing entry `lStar` carries ephemeral public key `u₁`,
3. If `aborted = true`, chronological signing entry `lStar` exists and contains a block message
   whose table index equals `jStar`. -/
def SimInv (lStar jStar : ℕ) (u₁ : P.G₁.Carrier d) (st : SimState P d) : Prop :=
  TableWf st.1 ∧
  (∀ entry, st.2.1.reverse[lStar]? = some entry → entry.2 = u₁) ∧
  (st.2.2 = true → ∃ entry, st.2.1.reverse[lStar]? = some entry ∧
    ∃ m ∈ imageBlockMessages entry.1.blocks,
      ∃ ρ : ZMod (P.G₀.order d), st.1.lookup m = some (jStar, ρ))

/-- The initial empty state `([], [], false)` satisfies `SimInv`. -/
theorem simInv_init (lStar jStar : ℕ) (u₁ : P.G₁.Carrier d) :
    SimInv P d lStar jStar u₁ ([], [], false) :=
  ⟨tableWf_nil, fun _ h => by simp at h, fun h => by simp at h⟩

/-- Unpack the three conjuncts of `SimInv`. -/
theorem simInv_iff (lStar jStar : ℕ) (u₁ : P.G₁.Carrier d) (st : SimState P d) :
    SimInv P d lStar jStar u₁ st ↔
      TableWf st.1 ∧
      (∀ entry, st.2.1.reverse[lStar]? = some entry → entry.2 = u₁) ∧
      (st.2.2 = true → ∃ entry, st.2.1.reverse[lStar]? = some entry ∧
        ∃ m ∈ imageBlockMessages entry.1.blocks,
          ∃ ρ : ZMod (P.G₀.order d), st.1.lookup m = some (jStar, ρ)) :=
  Iff.rfl

private theorem list_reverse_cons_getElem?_of_ne {α : Type*} (x : α) (l : List α) {i : ℕ}
    (hne : l.length ≠ i) :
    (x :: l).reverse[i]? = l.reverse[i]? := by
  rw [List.reverse_cons]
  by_cases hlt : i < l.length
  · rw [List.getElem?_append_left (by simp [hlt])]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem list_reverse_cons_getElem?_self {α : Type*} (x : α) (l : List α) :
    (x :: l).reverse[l.length]? = some x := by
  rw [List.reverse_cons, List.getElem?_append_right (by simp)]
  simp

/-- `idealSimHandler` preserves `SimInv` across any `OracleComp` program. -/
theorem simInv_idealSim {γ : Type}
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (α : (ZMod (P.G₀.order d))ˣ) (β : ZMod (P.G₀.order d)) (lStar jStar : ℕ)
    (prog : OracleComp (CroppableSpec P d BaseSig) γ)
    {st : SimState P d} {res : γ × SimState P d}
    (hinv : SimInv P d lStar jStar ((α : ZMod (P.G₀.order d)) • P.G₁.generator d) st)
    (hres : res ∈ ((OracleComp.interpret
      (idealSimHandler P d base K α β lStar jStar) prog).run st).support) :
    SimInv P d lStar jStar ((α : ZMod (P.G₀.order d)) • P.G₁.generator d) res.2 := by
  induction prog using OracleComp.induction generalizing st with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hres
    exact hres ▸ hinv
  | query_bind q cont ih =>
    change res ∈ ((OracleComp.interpret
      (idealSimHandler P d base K α β lStar jStar)
        (OracleComp.query q >>= cont)).run st).support at hres
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hres
    obtain ⟨⟨r, st₁⟩, h₁, h₂⟩ := hres
    obtain ⟨hwf, hpk, hab⟩ := hinv
    have hinv₁ : SimInv P d lStar jStar ((α : ZMod (P.G₀.order d)) • P.G₁.generator d) st₁ := by
      cases q with
      | inr x =>
        change (r, st₁) ∈ (((simOracle P d (β • P.G₀.generator d) jStar x).run st.1).bind fun p =>
          PMF.pure (p.1, (p.2, st.2.1, st.2.2))).support at h₁
        simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h₁
        obtain ⟨p, hp, hEq⟩ := h₁
        have hst₁ : st₁ = (p.2, st.2.1, st.2.2) := (Prod.mk.inj hEq).2
        rw [hst₁]
        have ⟨hwf', hpres, _⟩ := mem_support_simOracle P d hp
        refine ⟨hwf' hwf, hpk, fun htrue => ?_⟩
        obtain ⟨entry, hentry, m, hm, ρ, hlook⟩ := hab htrue
        exact ⟨entry, hentry, m, hm, ρ, hpres m (jStar, ρ) hlook⟩
      | inl img =>
        by_cases hlen : st.2.1.length = lStar
        · rw [idealSimHandler_inl_of_eq P d base K α β lStar jStar img st hlen] at h₁
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h₁
          obtain ⟨sPrime, _, p, hp, hEq⟩ := h₁
          have hst₁ : st₁ = (p.2,
              (img, (α : ZMod (P.G₀.order d)) • P.G₁.generator d) :: st.2.1,
              st.2.2 || hasJStar P d img p.2 jStar) := (Prod.mk.inj hEq).2
          rw [hst₁]
          have ⟨hwf', _⟩ := mem_support_interpret_simOracle P d hp
          have habFalse : st.2.2 = false := by
            by_contra hne
            have htrue : st.2.2 = true := by cases h : st.2.2 <;> simp_all
            obtain ⟨entry, hentry, _⟩ := hab htrue
            have hnone : st.2.1.reverse[lStar]? = none :=
              List.getElem?_eq_none (by simp [hlen])
            rw [hnone] at hentry
            exact absurd hentry (by simp)
          refine ⟨hwf' hwf, fun entry hentry => ?_, fun htrue => ?_⟩
          · rw [← hlen, list_reverse_cons_getElem?_self] at hentry
            injection hentry with hE
            rw [← hE]
          · simp only [habFalse, Bool.false_or] at htrue
            obtain ⟨i, j, ρ, hlook⟩ := (hasJStar_eq_true_iff P d img p.2 jStar).mp htrue
            refine ⟨(img, (α : ZMod (P.G₀.order d)) • P.G₁.generator d), ?_,
              encodeBlockMsg (i.1 + 1) (j.1 + 1) (img.blocks i j),
              (mem_imageBlockMessages_iff img.blocks _).mpr ⟨i, j, rfl⟩, ρ, hlook⟩
            rw [← hlen, list_reverse_cons_getElem?_self]
        · rw [idealSimHandler_inl_of_ne P d base K α β lStar jStar img st hlen] at h₁
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h₁
          obtain ⟨k, _, sPrime, _, p, hp, hEq⟩ := h₁
          have hst₁ : st₁ = (p.2, (img, p.1.ephemeralPk) :: st.2.1, st.2.2) :=
            (Prod.mk.inj hEq).2
          rw [hst₁]
          have ⟨hwf', hpres⟩ := mem_support_interpret_simOracle P d hp
          refine ⟨hwf' hwf, fun entry hentry => ?_, fun htrue => ?_⟩
          · rw [list_reverse_cons_getElem?_of_ne _ _ hlen] at hentry
            exact hpk entry hentry
          · obtain ⟨entry, hentry, m, hm, ρ, hlook⟩ := hab htrue
            refine ⟨entry, ?_, m, hm, ρ, hpres m (jStar, ρ) hlook⟩
            rwa [list_reverse_cons_getElem?_of_ne _ _ hlen]
    exact ih r hinv₁ h₂

end SimCore

section SimProjection

variable (P : PairingGroupFamily) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
variable {BasePK BaseSK BaseSig : Type}

private theorem bind_uniform_smul_generator {α : Type*} (f : P.G₀.Carrier d → PMF α) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ => f (γ • P.G₀.generator d)) =
      (PMF.uniformOfFintype (P.G₀.Carrier d)).bind f := by
  let e : ZMod (P.G₀.order d) ≃ P.G₀.Carrier d :=
    Equiv.ofBijective _ (P.G₀.smul_generator_bijective d)
  ext y
  rw [PMF.bind_apply, PMF.bind_apply, ← e.tsum_eq]
  refine tsum_congr fun γ => ?_
  simp only [PMF.uniformOfFintype_apply, Fintype.card_congr e, e, Equiv.ofBijective_apply]

/-- Projecting `simOracle` via `projTable` yields exact `PMF` equality to `ROMSignature.oracle`. -/
theorem simOracle_proj (v₀ : P.G₀.Carrier d) (jStar : ℕ) (q : List Bool) (t : SimTable P d) :
    ((simOracle P d v₀ jStar q).run t).map (fun (h, t') => (h, projTable P d v₀ jStar t')) =
      (ROMSignature.oracle (P.G₀.Carrier d) q).run (projTable P d v₀ jStar t) := by
  have hcongr := list_lookup_listBool_beq_eq q (projTable P d v₀ jStar t)
  have hproj := lookup_projTable P d v₀ jStar t q
  change (match t.lookup q with
    | some (idx, ρ) => PMF.pure (simEval P d v₀ jStar idx ρ, t)
    | none =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun ρ =>
        let idx := t.length
        PMF.pure (simEval P d v₀ jStar idx ρ, (q, (idx, ρ)) :: t)).map
      (fun (h, t') => (h, projTable P d v₀ jStar t')) =
    (ROMSignature.oracle (P.G₀.Carrier d) q).run (projTable P d v₀ jStar t)
  cases hq : t.lookup q with
  | some p =>
    rcases p with ⟨idx, ρ⟩
    have hq' : @List.lookup _ _ instBEqOfDecidableEq q (projTable P d v₀ jStar t) =
        some (simEval P d v₀ jStar idx ρ) := by
      rw [← hcongr, hproj, hq]; rfl
    rw [ROMSignature.run_oracle_of_lookup_eq_some hq', PMF.pure_map]
  | none =>
    have hq' : @List.lookup _ _ instBEqOfDecidableEq q (projTable P d v₀ jStar t) = none := by
      rw [← hcongr, hproj, hq]; rfl
    rw [ROMSignature.run_oracle_of_lookup_eq_none hq', PMF.map_bind]
    simp only [PMF.pure_map, projTable, List.map_cons]
    by_cases hidx : t.length = jStar
    · simp only [simEval, hidx, ↓reduceIte]
      rw [P.G₀.uniform_smul_generator_add d v₀
        (fun h => PMF.pure (h, (q, h) :: List.map _ t))]
      exact bind_uniform_smul_generator P d (fun h => PMF.pure (h, (q, h) :: List.map _ t))
    · simp only [simEval, hidx, ↓reduceIte]
      exact bind_uniform_smul_generator P d (fun h => PMF.pure (h, (q, h) :: List.map _ t))

/-- Projecting any RO program interpreted against `simOracle` equals `ROMSignature.oracle`. -/
theorem interpret_simOracle_proj {α : Type} (v₀ : P.G₀.Carrier d) (jStar : ℕ)
    (prog : OracleComp (fun _ : List Bool => P.G₀.Carrier d) α) (t : SimTable P d) :
    ((OracleComp.interpret (simOracle P d v₀ jStar) prog).run t).map
        (fun (a, t') => (a, projTable P d v₀ jStar t')) =
      (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d)) prog).run
        (projTable P d v₀ jStar t) := by
  induction prog using OracleComp.induction generalizing t with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map]
  | query_bind q cont ih =>
    change ((OracleComp.interpret (simOracle P d v₀ jStar)
      (OracleComp.query q >>= cont)).run t).map
        (fun (a, t') => (a, projTable P d v₀ jStar t')) =
      (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
        (OracleComp.query q >>= cont)).run (projTable P d v₀ jStar t)
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      PMF.monad_bind_eq_bind, PMF.map_bind]
    have hstep := simOracle_proj P d v₀ jStar q t
    rw [← hstep, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨h, t'⟩ _ => ih h t'

/-- Real-game handler with query `lStar` pinned to ephemeral key `α`. -/
noncomputable def realFixedHandler
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (α : (ZMod (P.G₀.order d))ˣ) (lStar : ℕ) :
    (q : ImageGrid (List Bool) ⊕ List Bool) →
      StateT (RealGameState P d) PMF (CroppableSpec P d BaseSig q)
  | .inl img => fun st =>
    if st.2.length = lStar then
      let pk := (α : ZMod (P.G₀.order d)) • P.G₁.generator d
      (ProbComp.eval (base.sign K (encodeHeaderMsg img.width img.height
        (P.G₁.encode d pk)))).bind fun sPrime =>
        ((OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
          (romSignBlocks P d (α : ZMod (P.G₀.order d)) sPrime img.blocks)).run st.1).bind
            fun res =>
              PMF.pure (res.1, (res.2, (img, res.1.ephemeralPk) :: st.2))
    else
      ((romSign P d base K img).run st.1).bind fun res =>
        PMF.pure (res.1, (res.2, (img, res.1.ephemeralPk) :: st.2))
  | .inr x => fun st =>
    ((ROMSignature.oracle (P.G₀.Carrier d) x).run st.1).bind fun res =>
      PMF.pure (res.1, (res.2, st.2))

/-- **Step A.1**: projecting `idealSimHandler` through `projTable` yields exact `PMF` equality to
`realFixedHandler`. -/
theorem idealSim_proj_eq_realFixed {γ : Type}
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (α : (ZMod (P.G₀.order d))ˣ) (β : ZMod (P.G₀.order d)) (lStar jStar : ℕ)
    (prog : OracleComp (CroppableSpec P d BaseSig) γ)
    (table : SimTable P d) (signed : List (ImageGrid (List Bool) × P.G₁.Carrier d))
    (aborted : Bool) :
    ((OracleComp.interpret (idealSimHandler P d base K α β lStar jStar) prog).run
        (table, signed, aborted)).map
      (fun (a, (t', s', _)) => (a, (projTable P d (β • P.G₀.generator d) jStar t', s'))) =
    (OracleComp.interpret (realFixedHandler P d base K α lStar) prog).run
      (projTable P d (β • P.G₀.generator d) jStar table, signed) := by
  induction prog using OracleComp.induction generalizing table signed aborted with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map]
  | query_bind q cont ih =>
    change ((OracleComp.interpret (idealSimHandler P d base K α β lStar jStar)
      (OracleComp.query q >>= cont)).run (table, signed, aborted)).map
        (fun (a, (t', s', _)) => (a, (projTable P d (β • P.G₀.generator d) jStar t', s'))) =
      (OracleComp.interpret (realFixedHandler P d base K α lStar)
        (OracleComp.query q >>= cont)).run
        (projTable P d (β • P.G₀.generator d) jStar table, signed)
    cases q with
    | inr x =>
      have hstep₁ : (idealSimHandler P d base K α β lStar jStar (.inr x)).run
          (table, signed, aborted) =
          ((simOracle P d (β • P.G₀.generator d) jStar x).run table).bind fun res =>
            PMF.pure (res.1, (res.2, signed, aborted)) := rfl
      have hstep₂ : (realFixedHandler P d base K α lStar (.inr x)).run
          (projTable P d (β • P.G₀.generator d) jStar table, signed) =
          ((ROMSignature.oracle (P.G₀.Carrier d) x).run
            (projTable P d (β • P.G₀.generator d) jStar table)).bind fun res =>
            PMF.pure (res.1, (res.2, signed)) := rfl
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        hstep₁, hstep₂, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_bind, PMF.map_bind]
      rw [← simOracle_proj P d (β • P.G₀.generator d) jStar x table, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun res _ => ih res.1 res.2 signed aborted
    | inl img =>
      have hstep₂ : (realFixedHandler P d base K α lStar (.inl img)).run
          (projTable P d (β • P.G₀.generator d) jStar table, signed) =
          if signed.length = lStar then
            let pk := (α : ZMod (P.G₀.order d)) • P.G₁.generator d
            (ProbComp.eval (base.sign K (encodeHeaderMsg img.width img.height
              (P.G₁.encode d pk)))).bind fun sPrime =>
              ((OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
                (romSignBlocks P d (α : ZMod (P.G₀.order d)) sPrime img.blocks)).run
                  (projTable P d (β • P.G₀.generator d) jStar table)).bind fun res =>
                    PMF.pure (res.1, (res.2, (img, res.1.ephemeralPk) :: signed))
          else
            ((romSign P d base K img).run
              (projTable P d (β • P.G₀.generator d) jStar table)).bind fun res =>
                PMF.pure (res.1, (res.2, (img, res.1.ephemeralPk) :: signed)) := rfl
      by_cases hlen : signed.length = lStar
      · have hstep₁ := idealSimHandler_inl_of_eq P d base K α β lStar jStar img
          (table, signed, aborted) hlen
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
          hstep₁, hstep₂, hlen, ↓reduceIte, interpret_romSignBlocks, PMF.monad_bind_eq_bind,
          PMF.pure_bind, PMF.bind_bind, PMF.map_bind]
        refine PMF.bind_congr_on_support _ _ _ fun sPrime _ => ?_
        rw [← interpret_simOracle_proj P d (β • P.G₀.generator d) jStar
          (romHashMatrix P d img.blocks) table, PMF.bind_map]
        refine PMF.bind_congr_on_support _ _ _ fun res _ => ?_
        exact ih _ res.2 _ _
      · have hstep₁ := idealSimHandler_inl_of_ne P d base K α β lStar jStar img
          (table, signed, aborted) hlen
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
          hstep₁, hstep₂, hlen, ↓reduceIte, romSign_run, PMF.monad_bind_eq_bind,
          PMF.pure_bind, PMF.bind_bind, PMF.map_bind]
        refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
        refine PMF.bind_congr_on_support _ _ _ fun sPrime _ => ?_
        rw [← interpret_simOracle_proj P d (β • P.G₀.generator d) jStar
          (romSignBlocks P d (k : ZMod (P.G₀.order d)) sPrime img.blocks) table, PMF.bind_map]
        refine PMF.bind_congr_on_support _ _ _ fun res _ => ?_
        exact ih res.1 res.2 ((img, res.1.ephemeralPk) :: signed) aborted

private theorem realFixed_eq_realGame_of_lt {γ : Type}
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (α : (ZMod (P.G₀.order d))ˣ) (lStar : ℕ)
    (prog : OracleComp (CroppableSpec P d BaseSig) γ)
    (cache : List (List Bool × P.G₀.Carrier d))
    (signed : List (ImageGrid (List Bool) × P.G₁.Carrier d))
    (hlt : lStar < signed.length) :
    (OracleComp.interpret (realFixedHandler P d base K α lStar) prog).run (cache, signed) =
      (OracleComp.interpret (realGameHandler P d base K) prog).run (cache, signed) := by
  induction prog using OracleComp.induction generalizing cache signed with
  | pure a => rfl
  | query_bind q cont ih =>
    change (OracleComp.interpret (realFixedHandler P d base K α lStar)
      (OracleComp.query q >>= cont)).run (cache, signed) =
      (OracleComp.interpret (realGameHandler P d base K)
        (OracleComp.query q >>= cont)).run (cache, signed)
    cases q with
    | inr x =>
      have h1 : (realFixedHandler P d base K α lStar (.inr x)).run (cache, signed) =
          ((ROMSignature.oracle (P.G₀.Carrier d) x).run cache).bind fun res =>
            PMF.pure (res.1, (res.2, signed)) := rfl
      have h2 := realGameHandler_inr P d base K x (cache, signed)
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        h1, h2, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_bind]
      refine PMF.bind_congr_on_support _ _ _ fun res _ => ih res.1 res.2 signed hlt
    | inl img =>
      have hne : signed.length ≠ lStar := by omega
      have h1 : (realFixedHandler P d base K α lStar (.inl img)).run (cache, signed) =
          ((romSign P d base K img).run cache).bind fun res =>
            PMF.pure (res.1, (res.2, (img, res.1.ephemeralPk) :: signed)) := by
        change (if signed.length = lStar then _ else _) = _
        simp only [hne, ↓reduceIte]
      have h2 := realGameHandler_inl P d base K img (cache, signed)
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        h1, h2, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_bind]
      refine PMF.bind_congr_on_support _ _ _ fun res _ =>
        ih res.1 res.2 ((img, res.1.ephemeralPk) :: signed) (by simp; omega)

/-- **Step A.2**: averaging `realFixedHandler` over uniform `α : (ZMod r)ˣ` recovers
`realGameHandler` identically. -/
theorem bind_uniform_realFixed_eq_realGame {γ : Type}
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig) (K : BaseSK)
    (lStar : ℕ) (prog : OracleComp (CroppableSpec P d BaseSig) γ)
    (cache : List (List Bool × P.G₀.Carrier d))
    (signed : List (ImageGrid (List Bool) × P.G₁.Carrier d)) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun α =>
      (OracleComp.interpret (realFixedHandler P d base K α lStar) prog).run (cache, signed)) =
    (OracleComp.interpret (realGameHandler P d base K) prog).run (cache, signed) := by
  induction prog using OracleComp.induction generalizing cache signed with
  | pure a =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.bind_const]
  | query_bind q cont ih =>
    change ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun α =>
      (OracleComp.interpret (realFixedHandler P d base K α lStar)
        (OracleComp.query q >>= cont)).run (cache, signed)) =
      (OracleComp.interpret (realGameHandler P d base K)
        (OracleComp.query q >>= cont)).run (cache, signed)
    by_cases hlt : lStar < signed.length
    · simp only [realFixed_eq_realGame_of_lt P d base K _ lStar _ cache signed hlt, PMF.bind_const]
    · cases q with
      | inr x =>
        have h1 : ∀ α, (realFixedHandler P d base K α lStar (.inr x)).run (cache, signed) =
            ((ROMSignature.oracle (P.G₀.Carrier d) x).run cache).bind fun res =>
              PMF.pure (res.1, (res.2, signed)) := fun _ => rfl
        have h2 := realGameHandler_inr P d base K x (cache, signed)
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
          h1, h2, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_bind]
        rw [PMF.bind_comm]
        refine PMF.bind_congr_on_support _ _ _ fun res _ => ih res.1 res.2 signed
      | inl img =>
        have h2 := realGameHandler_inl P d base K img (cache, signed)
        by_cases heq : signed.length = lStar
        · have h1 : ∀ α, (realFixedHandler P d base K α lStar (.inl img)).run (cache, signed) =
              (ProbComp.eval (base.sign K (encodeHeaderMsg img.width img.height
                (P.G₁.encode d ((α : ZMod (P.G₀.order d)) • P.G₁.generator d))))).bind
                  fun sPrime =>
                  ((OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
                    (romSignBlocks P d (α : ZMod (P.G₀.order d)) sPrime img.blocks)).run
                      cache).bind fun res =>
                        PMF.pure (res.1, (res.2, (img, res.1.ephemeralPk) :: signed)) := by
            intro α
            change (if signed.length = lStar then _ else _) = _
            simp only [heq, ↓reduceIte]
          simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
            h1, h2, romSign_run, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_bind]
          refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
          refine PMF.bind_congr_on_support _ _ _ fun sPrime _ => ?_
          refine PMF.bind_congr_on_support _ _ _ fun res _ => ?_
          exact realFixed_eq_realGame_of_lt P d base K α lStar (cont res.1) res.2
            ((img, res.1.ephemeralPk) :: signed) (by simp [heq])
        · have h1 : ∀ α, (realFixedHandler P d base K α lStar (.inl img)).run (cache, signed) =
              ((romSign P d base K img).run cache).bind fun res =>
                PMF.pure (res.1, (res.2, (img, res.1.ephemeralPk) :: signed)) := by
            intro α
            change (if signed.length = lStar then _ else _) = _
            simp only [heq, ↓reduceIte]
          simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
            h1, h2, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_bind]
          rw [PMF.bind_comm]
          refine PMF.bind_congr_on_support _ _ _ fun res _ =>
            ih res.1 res.2 ((img, res.1.ephemeralPk) :: signed)

end SimProjection

end Papers.arxiv_2512_01845
