module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin D. Kim, Daniel Alabi, Lav R.
   Varshney, "Scalable Multiterminal Key Agreement via Error-Correcting Codes", arXiv:2512.18025
   (v1), https://arxiv.org/abs/2512.18025v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Entropy.IMeasure
public import PaperLib.InformationTheory.Entropy.SlepianWolf
public import Mathlib.Order.Partition.Finpartition

/-!
# Operational Multiterminal SKA, Reed–Solomon Secret Sharing, and McGill MMI Definitions

This module defines the foundational mathematical structures for the formalization of
`arXiv:2512.18025v1` (*Scalable Multiterminal Key Agreement via Error-Correcting Codes*):

1. **Operational multiterminal SKA & secret key capacity** (Defs. 1–3, Eqs. (1)–(3), Fig. 1):
   interactive public-discussion protocols `SKAProtocol`, joint source-randomness distribution
   `samplePMF`, key uniformity/secrecy leakage `secrecyGap`, active-user decoding error
   `recoverErrorProb`, asymptotic validity `IsValidSKAProtocolFamily`, achievability
   `IsAchievableSKARate`, and `secretKeyCapacity`.
2. **MDS and Reed–Solomon setups** (Defs. 4–5): bridge `isMDS_iff_minDist_eq` for `TauCeti.IsMDS`,
   nonzero-point Reed–Solomon setup `RSEncodingSetup`, polynomial secret encoding
   `rsMessagePoly`/`rsEncode`, generator matrix presentation, and uniform linear-code source
   distribution `linearCodeSourcePMF`.
3. **McGill's multivariate mutual information** (Def. 6): `mcgillMMI` and its exact
   identification `mcgillMMI_eq_iMeasureAtom` with `InformationTheory.iMeasureAtom`.

## Main declarations

* `Papers.arxiv_2512_18025.SKAProtocol`: interactive multiterminal public-discussion protocol.
* `Papers.arxiv_2512_18025.IsValidSKAProtocolFamily`, `IsAchievableSKARate`,
  `secretKeyCapacity`: operational secret key agreement and capacity.
* `Papers.arxiv_2512_18025.isMDS_iff_minDist_eq`, `RSEncoding`, `RSEncoding.encode`,
  `linearCodeSourcePMF`: MDS and Reed–Solomon coding structures.
* `Papers.arxiv_2512_18025.mcgillMMI`, `mcgillMMI_eq_iMeasureAtom`: McGill's MMI and Yeung
  $I$-measure equivalence.

## Source correspondence

* `main.tex` (`arXiv:2512.18025v1`):
  - Def. 1 (`main.tex:138–140`) and Fig. 1 (`main.tex:122–127`, `fig1.png`): `SKAProtocol`.
  - Def. 2 (`main.tex:142–157`): `IsValidSKAProtocolFamily`, `pmfCondEntropyReal`, `secrecyGap`,
    `recoverErrorProb`.
  - Def. 3 (`main.tex:159–168`): `IsAchievableSKARate`, `secretKeyCapacity`.
  - Def. 4 (`main.tex:177–179`): `TauCeti.IsMDS`, `isMDS_iff_minDist_eq`.
  - Def. 5 (`main.tex:183–200`): `RSEncoding`, `RSEncoding.messagePoly`,
    `RSEncoding.encode`, `RSEncoding.encode_eq_vecMul`.
  - Def. 6 (`main.tex:204–212`): `mcgillMMI`, `mcgillMMI_eq_iMeasureAtom`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix Polynomial
open Filter Topology InformationTheory

namespace Papers.arxiv_2512_18025

/-! ### 1. Operational Multiterminal SKA and Secret Key Capacity (Defs. 1–3) -/

section OperationalSKA

/-- Real-valued discrete conditional Shannon entropy $H(X \mid Y) = H(X, Y) - H(Y)$ for a
joint probability mass function `r : PMF (X × Y)` on finite types. -/
def pmfCondEntropyReal {X Y : Type*} [Fintype X] [Fintype Y] (r : PMF (X × Y)) : ℝ :=
  pmfShannonEntropyReal r - pmfShannonEntropyReal (r.map Prod.snd)

/-- Definitional unfolding of `pmfCondEntropyReal`. -/
theorem pmfCondEntropyReal_def {X Y : Type*} [Fintype X] [Fintype Y] (r : PMF (X × Y)) :
    pmfCondEntropyReal r = pmfShannonEntropyReal r - pmfShannonEntropyReal (r.map Prod.snd) := by
  rfl

/-- An `m`-block interactive multiterminal communication and secret key agreement protocol over a
finite terminal set `V` with private source alphabets `α : V → Type*` (`Fig. 1`, Defs. 1–2):
each terminal `i` holds private `m`-block source `Z_i^m` and independent local randomness
`U_i ~ randPMF i`, exchanges `rounds` sequential public broadcast messages `msgFn t` depending
causally on prior messages and one terminal's private view, produces a key in `Fin keyCard`, and
equips each terminal `i` with a local decoder `dec i`. -/
structure SKAProtocol (V : Type*) [Fintype V] (α : V → Type*) [∀ i, Fintype (α i)]
    (m : ℕ) where
  /-- Cardinality of terminal `i`'s local randomness alphabet. -/
  uCard : V → ℕ
  /-- Distribution of terminal `i`'s independent local randomness. -/
  randPMF : ∀ i : V, PMF (Fin (uCard i))
  /-- Number of sequential public broadcast rounds. -/
  rounds : ℕ
  /-- Alphabet cardinality of the round-`t` public message. -/
  msgCard : Fin rounds → ℕ
  /-- Terminal broadcasting in round `t`. -/
  speaker : Fin rounds → V
  /-- Deterministic round-`t` message function of speaker `speaker t`'s private source `m`-block,
  its local randomness, and all earlier public broadcasts. -/
  msgFn :
    ∀ t : Fin rounds,
      (Fin m → α (speaker t)) →
      Fin (uCard (speaker t)) →
      (∀ s : Fin t.val, Fin (msgCard ⟨s.val, s.isLt.trans t.isLt⟩)) →
      Fin (msgCard t)
  /-- Key alphabet cardinality `|\mathcal{K}|`. -/
  keyCard : ℕ
  /-- Reference secret key generated on the protocol probability space. -/
  keyFn : (Fin m → ∀ i : V, α i) → (∀ i : V, Fin (uCard i)) → Fin keyCard
  /-- Terminal `i`'s secret-key reconstruction function from `(Z_i^m, U_i, F)`. -/
  dec :
    ∀ i : V,
      (Fin m → α i) →
      Fin (uCard i) →
      (∀ t : Fin rounds, Fin (msgCard t)) →
      Fin keyCard

namespace SKAProtocol

variable {V : Type*} [Fintype V] {α : V → Type*} [∀ i, Fintype (α i)] {m : ℕ}

/-- Causal round-`t` public broadcast generated by `proto` from source matrix `z` and local
randomness tuple `u`. -/
def roundMsg (proto : SKAProtocol V α m) (z : Fin m → ∀ i : V, α i)
    (u : ∀ i : V, Fin (proto.uCard i)) (t : ℕ) (ht : t < proto.rounds) :
    Fin (proto.msgCard ⟨t, ht⟩) :=
  proto.msgFn ⟨t, ht⟩ (fun k ↦ z k (proto.speaker ⟨t, ht⟩)) (u (proto.speaker ⟨t, ht⟩))
    (fun s ↦ proto.roundMsg z u s.val (Nat.lt_trans s.isLt ht))
termination_by t

/-- Recursive equation for `roundMsg`. -/
theorem roundMsg_eq (proto : SKAProtocol V α m) (z : Fin m → ∀ i : V, α i)
    (u : ∀ i : V, Fin (proto.uCard i)) (t : ℕ) (ht : t < proto.rounds) :
    proto.roundMsg z u t ht =
      proto.msgFn ⟨t, ht⟩ (fun k ↦ z k (proto.speaker ⟨t, ht⟩)) (u (proto.speaker ⟨t, ht⟩))
        (fun s ↦ proto.roundMsg z u s.val (Nat.lt_trans s.isLt ht)) := by
  rw [roundMsg]

/-- Complete public discussion transcript `F = (F_0, ..., F_{r-1})` produced by `proto`. -/
def transcript (proto : SKAProtocol V α m) (z : Fin m → ∀ i : V, α i)
    (u : ∀ i : V, Fin (proto.uCard i)) (t : Fin proto.rounds) : Fin (proto.msgCard t) :=
  proto.roundMsg z u t.val t.isLt

/-- Definitional unfolding of `transcript`. -/
theorem transcript_def (proto : SKAProtocol V α m) (z : Fin m → ∀ i : V, α i)
    (u : ∀ i : V, Fin (proto.uCard i)) :
    proto.transcript z u = fun t : Fin proto.rounds ↦ proto.roundMsg z u t.val t.isLt := by
  rfl

/-- Evaluation of `transcript` at round `t`. -/
theorem transcript_apply (proto : SKAProtocol V α m) (z : Fin m → ∀ i : V, α i)
    (u : ∀ i : V, Fin (proto.uCard i)) (t : Fin proto.rounds) :
    proto.transcript z u t =
      proto.msgFn t (fun k ↦ z k (proto.speaker t)) (u (proto.speaker t))
        (fun s ↦ proto.transcript z u ⟨s.val, s.isLt.trans t.isLt⟩) := by
  rw [transcript, roundMsg_eq]
  rfl

/-- Local randomness type `Fin (proto.uCard i)` is nonempty for every terminal `i`. -/
theorem uCard_pos (proto : SKAProtocol V α m) (i : V) : 0 < proto.uCard i := by
  obtain ⟨u₀, _⟩ := PMF.support_nonempty (proto.randPMF i)
  exact Fin.pos_iff_nonempty.mpr ⟨u₀⟩

/-- Key space `Fin proto.keyCard` is nonempty whenever source `P` is a PMF. -/
theorem keyCard_pos (P : PMF (∀ i : V, α i)) (proto : SKAProtocol V α m) : 0 < proto.keyCard := by
  obtain ⟨z₀, _⟩ := PMF.support_nonempty P
  have hu : Nonempty (∀ i : V, Fin (proto.uCard i)) :=
    ⟨fun i ↦ Classical.choice (Fin.pos_iff_nonempty.mp (proto.uCard_pos i))⟩
  exact Fin.pos_iff_nonempty.mpr ⟨proto.keyFn (fun _ ↦ z₀) hu.some⟩

/-- Joint source-and-randomness probability mass function on `m` i.i.d. copies of `P` paired
with independent local randomness `(U_i)_{i ∈ V}`. -/
def samplePMF (P : PMF (∀ i : V, α i)) (proto : SKAProtocol V α m) :
    PMF ((Fin m → ∀ i : V, α i) × (∀ i : V, Fin (proto.uCard i))) :=
  (PMF.pi (fun _ : Fin m ↦ P)).bind fun z ↦
    (PMF.pi proto.randPMF).map fun u ↦ (z, u)

/-- Definitional unfolding of `samplePMF`. -/
theorem samplePMF_def (P : PMF (∀ i : V, α i)) (proto : SKAProtocol V α m) :
    proto.samplePMF P =
      (PMF.pi (fun _ : Fin m ↦ P)).bind fun z ↦
        (PMF.pi proto.randPMF).map fun u ↦ (z, u) := by
  rfl

/-- Pointwise mass formula for `samplePMF`. -/
@[simp, grind =]
theorem samplePMF_apply (P : PMF (∀ i : V, α i)) (proto : SKAProtocol V α m)
    (z : Fin m → ∀ i : V, α i) (u : ∀ i : V, Fin (proto.uCard i)) :
    proto.samplePMF P (z, u) = (PMF.pi (fun _ : Fin m ↦ P) z) * (PMF.pi proto.randPMF u) := by
  classical
  rw [samplePMF_def, PMF.bind_apply]
  have h1 : ∀ z' : Fin m → ∀ i : V, α i,
      (PMF.pi (fun _ : Fin m ↦ P) z') * ((PMF.pi proto.randPMF).map (fun u' ↦ (z', u')) (z, u)) =
        if z' = z then (PMF.pi (fun _ : Fin m ↦ P) z) * (PMF.pi proto.randPMF u) else 0 := by
    intro z'
    by_cases hz : z' = z
    · subst hz
      simp only [↓reduceIte, PMF.map_apply]
      rw [tsum_eq_single u]
      · simp
      · intro u' hu'
        simp [hu'.symm]
    · simp only [hz, ↓reduceIte, PMF.map_apply]
      have hzero : ((PMF.pi proto.randPMF).map (fun u' ↦ (z', u')) (z, u)) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro a
        have hne : (z, u) ≠ (z', a) := fun h ↦ hz (congrArg Prod.fst h).symm
        simp [hne]
      rw [PMF.map_apply] at hzero
      rw [hzero, mul_zero]
  simp_rw [h1]
  rw [tsum_eq_single z]
  · simp
  · intro z' hz'
    simp [hz']

/-- Joint distribution of `(K, F)` under `proto` and source `P`. -/
def keyTranscriptPMF (P : PMF (∀ i : V, α i)) (proto : SKAProtocol V α m) :
    PMF (Fin proto.keyCard × (∀ t : Fin proto.rounds, Fin (proto.msgCard t))) :=
  (proto.samplePMF P).map fun ω ↦ (proto.keyFn ω.1 ω.2, proto.transcript ω.1 ω.2)

/-- Definitional unfolding of `keyTranscriptPMF`. -/
theorem keyTranscriptPMF_def (P : PMF (∀ i : V, α i)) (proto : SKAProtocol V α m) :
    proto.keyTranscriptPMF P =
      (proto.samplePMF P).map fun ω ↦ (proto.keyFn ω.1 ω.2, proto.transcript ω.1 ω.2) := by
  rfl

/-- Key uniformity/secrecy gap $\log |\mathcal{K}| - H(K \mid F)$ (Eq. (1)). -/
def secrecyGap (P : PMF (∀ i : V, α i)) (proto : SKAProtocol V α m) : ℝ :=
  Real.log (proto.keyCard : ℝ) - pmfCondEntropyReal (proto.keyTranscriptPMF P)

/-- Definitional unfolding of `secrecyGap`. -/
theorem secrecyGap_def (P : PMF (∀ i : V, α i)) (proto : SKAProtocol V α m) :
    proto.secrecyGap P =
      Real.log (proto.keyCard : ℝ) - pmfCondEntropyReal (proto.keyTranscriptPMF P) := by
  rfl

/-- Reconstruction error probability $\Pr[K \neq \phi_i(Z_i^m, U_i, F)]$ at terminal `i`
(Eq. (2)). -/
def recoverErrorProb (P : PMF (∀ i : V, α i)) (proto : SKAProtocol V α m) (i : V) : ℝ :=
  ∑' ω : (Fin m → ∀ j : V, α j) × (∀ j : V, Fin (proto.uCard j)),
    if proto.keyFn ω.1 ω.2 ≠
        proto.dec i (fun k ↦ ω.1 k i) (ω.2 i) (proto.transcript ω.1 ω.2) then
      (proto.samplePMF P ω).toReal
    else 0

/-- Definitional unfolding of `recoverErrorProb`. -/
theorem recoverErrorProb_def (P : PMF (∀ i : V, α i)) (proto : SKAProtocol V α m) (i : V) :
    proto.recoverErrorProb P i =
      ∑' ω : (Fin m → ∀ j : V, α j) × (∀ j : V, Fin (proto.uCard j)),
        if proto.keyFn ω.1 ω.2 ≠
            proto.dec i (fun k ↦ ω.1 k i) (ω.2 i) (proto.transcript ω.1 ω.2) then
          (proto.samplePMF P ω).toReal
        else 0 := by
  rfl

/-- Finite-sum form of `recoverErrorProb` when `[DecidableEq V]` is available. -/
theorem recoverErrorProb_eq_sum [DecidableEq V] (P : PMF (∀ i : V, α i))
    (proto : SKAProtocol V α m) (i : V) :
    proto.recoverErrorProb P i =
      ∑ ω : (Fin m → ∀ j : V, α j) × (∀ j : V, Fin (proto.uCard j)),
        if proto.keyFn ω.1 ω.2 ≠
            proto.dec i (fun k ↦ ω.1 k i) (ω.2 i) (proto.transcript ω.1 ω.2) then
          (proto.samplePMF P ω).toReal
        else 0 := by
  rw [recoverErrorProb_def, tsum_fintype]

/-- Trivial zero-round protocol with key space `Fin 1`, used as a concrete canonical inhabitant
and rate-`0` achievability witness. -/
def trivial : SKAProtocol V α m where
  uCard _ := 1
  randPMF _ := PMF.pure 0
  rounds := 0
  msgCard t := Fin.elim0 t
  speaker t := Fin.elim0 t
  msgFn t := Fin.elim0 t
  keyCard := 1
  keyFn _ _ := 0
  dec _ _ _ _ := 0

@[simp]
theorem trivial_keyCard : (trivial (V := V) (α := α) (m := m)).keyCard = 1 := by
  rfl

@[simp]
theorem trivial_rounds : (trivial (V := V) (α := α) (m := m)).rounds = 0 := by
  rfl

private lemma pmfShannonEntropyReal_eq_zero_of_subsingleton {X : Type*} [Fintype X]
    (p : PMF X) (hsub : Subsingleton X) : pmfShannonEntropyReal p = 0 := by
  obtain ⟨x₀, _⟩ := PMF.support_nonempty p
  rw [pmfShannonEntropyReal_eq_zero_iff]
  refine ⟨x₀, ?_⟩
  ext x
  rw [Subsingleton.elim x x₀]
  have hsum : ∑' y : X, p y = 1 := p.tsum_coe
  rw [tsum_fintype, Finset.sum_eq_single x₀] at hsum
  · simp [hsum]
  · intro y _ hy
    exact False.elim (hy (Subsingleton.elim y x₀))
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ x₀))

@[simp]
theorem trivial_secrecyGap (P : PMF (∀ i : V, α i)) :
    (trivial (V := V) (α := α) (m := m)).secrecyGap P = 0 := by
  classical
  have hsub1 :
      Subsingleton (Fin (trivial (V := V) (α := α) (m := m)).keyCard ×
        ∀ t : Fin (trivial (V := V) (α := α) (m := m)).rounds,
          Fin ((trivial (V := V) (α := α) (m := m)).msgCard t)) := by
    refine ⟨fun a b ↦ Prod.ext (Fin.ext ?_) (funext fun t ↦ ?_)⟩
    · have ha : a.1.val < 1 := (trivial_keyCard (V := V) (α := α) (m := m)) ▸ a.1.isLt
      have hb : b.1.val < 1 := (trivial_keyCard (V := V) (α := α) (m := m)) ▸ b.1.isLt
      omega
    · exact Fin.elim0 (t.cast (trivial_rounds (V := V) (α := α) (m := m)))
  have hsub2 :
      Subsingleton (∀ t : Fin (trivial (V := V) (α := α) (m := m)).rounds,
        Fin ((trivial (V := V) (α := α) (m := m)).msgCard t)) :=
    ⟨fun _ _ ↦ funext fun t ↦
      Fin.elim0 (t.cast (trivial_rounds (V := V) (α := α) (m := m)))⟩
  have h1 : pmfShannonEntropyReal
      ((trivial (V := V) (α := α) (m := m)).keyTranscriptPMF P) = 0 :=
    pmfShannonEntropyReal_eq_zero_of_subsingleton _ hsub1
  have h2 : pmfShannonEntropyReal
      (((trivial (V := V) (α := α) (m := m)).keyTranscriptPMF P).map Prod.snd) = 0 :=
    pmfShannonEntropyReal_eq_zero_of_subsingleton _ hsub2
  simp [secrecyGap_def, pmfCondEntropyReal_def, h1, h2]

@[simp]
theorem trivial_recoverErrorProb (P : PMF (∀ i : V, α i)) (i : V) :
    (trivial (V := V) (α := α) (m := m)).recoverErrorProb P i = 0 := by
  classical
  rw [recoverErrorProb_eq_sum]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  have hkd : (trivial (V := V) (α := α) (m := m)).keyFn ω.1 ω.2 =
      (trivial (V := V) (α := α) (m := m)).dec i (fun k ↦ ω.1 k i) (ω.2 i)
        ((trivial (V := V) (α := α) (m := m)).transcript ω.1 ω.2) := by
    rfl
  simp [hkd]

end SKAProtocol

/-- Operational SKA validity (Def. 2, Eqs. (1)–(2)): a sequence of blocklength-`m` protocols
satisfies asymptotic key uniformity/secrecy $\frac{1}{m}(\log |\mathcal{K}_m| - H(K_m \mid F_m))
\to 0$ and vanishing decoding error $\Pr[K_m \neq \phi_i(Z_i^m, U_i, F_m)] \to 0$ for every
active user `i ∈ A`. -/
def IsValidSKAProtocolFamily {V : Type*} [Fintype V] {α : V → Type*} [∀ i, Fintype (α i)]
    (A : Finset V) (P : PMF (∀ i : V, α i)) (seq : ∀ m : ℕ, SKAProtocol V α m) : Prop :=
  Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * (seq m).secrecyGap P) atTop (nhds 0) ∧
    ∀ i ∈ A, Tendsto (fun m : ℕ ↦ (seq m).recoverErrorProb P i) atTop (nhds 0)

/-- Definitional unfolding of `IsValidSKAProtocolFamily`. -/
theorem isValidSKAProtocolFamily_def {V : Type*} [Fintype V] {α : V → Type*}
    [∀ i, Fintype (α i)] (A : Finset V) (P : PMF (∀ i : V, α i))
    (seq : ∀ m : ℕ, SKAProtocol V α m) :
    IsValidSKAProtocolFamily A P seq =
      (Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * (seq m).secrecyGap P) atTop (nhds 0) ∧
        ∀ i ∈ A, Tendsto (fun m : ℕ ↦ (seq m).recoverErrorProb P i) atTop (nhds 0)) := by
  rfl

/-- Equivalence characterization of `IsValidSKAProtocolFamily`. -/
@[simp, grind =]
theorem isValidSKAProtocolFamily_iff {V : Type*} [Fintype V] {α : V → Type*}
    [∀ i, Fintype (α i)] {A : Finset V} {P : PMF (∀ i : V, α i)}
    {seq : ∀ m : ℕ, SKAProtocol V α m} :
    IsValidSKAProtocolFamily A P seq ↔
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * (seq m).secrecyGap P) atTop (nhds 0) ∧
        ∀ i ∈ A, Tendsto (fun m : ℕ ↦ (seq m).recoverErrorProb P i) atTop (nhds 0) := by
  rfl

/-- Achievable secret key rate `R` (Def. 3, Eq. (3)): there exists a valid operational SKA
protocol family whose key rate $\frac{1}{m} \log |\mathcal{K}_m|$ converges to `R`. -/
def IsAchievableSKARate {V : Type*} [Fintype V] {α : V → Type*} [∀ i, Fintype (α i)]
    (A : Finset V) (P : PMF (∀ i : V, α i)) (R : ℝ) : Prop :=
  ∃ seq : ∀ m : ℕ, SKAProtocol V α m,
    IsValidSKAProtocolFamily A P seq ∧
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.log ((seq m).keyCard : ℝ)) atTop (nhds R)

/-- Definitional unfolding of `IsAchievableSKARate`. -/
theorem isAchievableSKARate_def {V : Type*} [Fintype V] {α : V → Type*} [∀ i, Fintype (α i)]
    (A : Finset V) (P : PMF (∀ i : V, α i)) (R : ℝ) :
    IsAchievableSKARate A P R =
      (∃ seq : ∀ m : ℕ, SKAProtocol V α m,
        IsValidSKAProtocolFamily A P seq ∧
          Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.log ((seq m).keyCard : ℝ)) atTop (nhds R)) := by
  rfl

/-- Secret key capacity $C_{\mathrm{S}}(A, Z_V)$ (Def. 3, Eq. (3)): supremum of all achievable
secret key rates for active user set `A` and correlated source `P`. -/
def secretKeyCapacity {V : Type*} [Fintype V] {α : V → Type*} [∀ i, Fintype (α i)]
    (A : Finset V) (P : PMF (∀ i : V, α i)) : ℝ :=
  sSup {R : ℝ | IsAchievableSKARate A P R}

/-- Definitional unfolding of `secretKeyCapacity`. -/
theorem secretKeyCapacity_def {V : Type*} [Fintype V] {α : V → Type*} [∀ i, Fintype (α i)]
    (A : Finset V) (P : PMF (∀ i : V, α i)) :
    secretKeyCapacity A P = sSup {R : ℝ | IsAchievableSKARate A P R} := by
  rfl

/-- Rate `0` is always achievable via the trivial protocol family, proving
`{R | IsAchievableSKARate A P R}` is nonempty. -/
theorem isAchievableSKARate_zero {V : Type*} [Fintype V] {α : V → Type*} [∀ i, Fintype (α i)]
    (A : Finset V) (P : PMF (∀ i : V, α i)) :
    IsAchievableSKARate A P 0 := by
  refine ⟨fun m ↦ SKAProtocol.trivial, ⟨?_, fun i _ ↦ ?_⟩, ?_⟩
  · simp [SKAProtocol.trivial_secrecyGap]
  · simp [SKAProtocol.trivial_recoverErrorProb]
  · simp [SKAProtocol.trivial_keyCard]

end OperationalSKA

/-! ### 2. MDS Codes, Reed–Solomon Secret-Sharing Setup, and Code Source PMF (Defs. 4–5) -/

section CodingAndRS

/-- Equivalence between `TauCeti.IsMDS C` and the explicit minimum-distance criterion
`C ≠ ⊥ ∧ d = n - k + 1` of Definition 4 (`main.tex:177–179`). -/
theorem isMDS_iff_minDist_eq {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    (C : TauCeti.LinearCode F ι) :
    TauCeti.IsMDS C ↔
      C ≠ ⊥ ∧ (C : Set (ι → F)).hammingMinDist = Fintype.card ι - Module.finrank F C + 1 := by
  constructor
  · intro h
    exact ⟨h.ne_bot, h.hammingMinDist_eq⟩
  · rintro ⟨hbot, hd⟩
    refine (TauCeti.isMDS_iff_of_ne_bot hbot).mpr ?_
    have hle : Module.finrank F C ≤ Fintype.card ι := by
      simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
    omega

/-- Uniform codeword source distribution `P_{Z_V}` associated to a linear code
`C : TauCeti.LinearCode F V` over a finite field `F` (`main.tex:331`). -/
def linearCodeSourcePMF {F V : Type*} [Field F] [Fintype F] [Fintype V]
    (C : TauCeti.LinearCode F V) : PMF (V → F) := by
  classical exact (PMF.uniformFintype C).map Subtype.val

/-- Identification of `linearCodeSourcePMF C` with `(PMF.uniformFintype C).map Subtype.val` for
any `[Fintype C]` instance. -/
theorem linearCodeSourcePMF_eq {F V : Type*} [Field F] [Fintype F] [Fintype V]
    (C : TauCeti.LinearCode F V) [Fintype C] :
    linearCodeSourcePMF C = (PMF.uniformFintype C).map Subtype.val := by
  ext x
  rw [linearCodeSourcePMF, PMF.map_apply, PMF.map_apply]
  simp only [PMF.uniformFintype_apply, Fintype.card_eq_nat_card]

/-- Evaluation of `linearCodeSourcePMF C` on a word `x : V → F`. -/
@[simp, grind =]
theorem linearCodeSourcePMF_apply {F V : Type*} [Field F] [Fintype F] [Fintype V]
    (C : TauCeti.LinearCode F V) [DecidablePred (· ∈ C)] (x : V → F) :
    linearCodeSourcePMF C x = if x ∈ C then (Nat.card C : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [linearCodeSourcePMF_eq C, PMF.map_apply]
  by_cases hx : x ∈ C
  · simp only [hx, ↓reduceIte]
    rw [tsum_eq_single ⟨x, hx⟩]
    · simp [PMF.uniformFintype_apply, Nat.card_eq_fintype_card]
    · intro c hc
      have hne : x ≠ c.1 := fun h ↦ hc (Subtype.ext h.symm)
      simp [hne]
  · simp only [hx, ↓reduceIte]
    refine tsum_eq_zero_iff.mpr fun c ↦ ?_
    have hne : x ≠ c.1 := fun h ↦ hx (h ▸ c.2)
    simp [hne]

/-- Support of `linearCodeSourcePMF C` is exactly `C`. -/
@[simp]
theorem support_linearCodeSourcePMF {F V : Type*} [Field F] [Fintype F] [Fintype V]
    (C : TauCeti.LinearCode F V) :
    (linearCodeSourcePMF C).support = (C : Set (V → F)) := by
  classical
  ext x
  simp only [PMF.mem_support_iff, linearCodeSourcePMF_apply, SetLike.mem_coe]
  by_cases hx : x ∈ C
  · simp [hx]
  · simp [hx]

/-- Reed–Solomon secret-sharing encoding parameters for Definition 5 (`\label{RS}`,
`main.tex:183–200`): $1 \le k \le n$, pairwise distinct nonzero evaluation points
`α : Fin n → Fˣ`, and nonzero column multipliers `v : Fin n → Fˣ`. -/
@[ext]
structure RSEncoding (F : Type*) [Field F] (n k : ℕ) where
  /-- Code dimension lower bound `1 ≤ k`. -/
  hk1 : 1 ≤ k
  /-- Dimension at most blocklength `k ≤ n`. -/
  hkn : k ≤ n
  /-- Nonzero pairwise distinct evaluation points `α_1, ..., α_n ∈ Fˣ`. -/
  α : Fin n → Fˣ
  /-- Injectivity (pairwise distinctness) of evaluation points. -/
  hα : Function.Injective α
  /-- Nonzero column coefficients `v_1, ..., v_n ∈ Fˣ`. -/
  v : Fin n → Fˣ

namespace RSEncoding

variable {F : Type*} [Field F] {n k : ℕ}

/-- Underlying field evaluation points `Fin n → F`. -/
def evalPts (S : RSEncoding F n k) : Fin n → F := fun i ↦ (S.α i : F)

/-- Definitional unfolding of `evalPts`. -/
theorem evalPts_def (S : RSEncoding F n k) : S.evalPts = fun i ↦ (S.α i : F) := by
  rfl

/-- Underlying evaluation points are injective. -/
theorem evalPts_injective (S : RSEncoding F n k) : Function.Injective S.evalPts :=
  fun _ _ h ↦ S.hα (Units.ext h)

/-- Underlying evaluation points are all nonzero. -/
theorem evalPts_ne_zero (S : RSEncoding F n k) (i : Fin n) : S.evalPts i ≠ 0 :=
  (S.α i).ne_zero

/-- The `(n, k)` Generalized Reed–Solomon code `TauCeti.grsCode` determined by `S`. -/
def code (S : RSEncoding F n k) : TauCeti.LinearCode F (Fin n) :=
  TauCeti.grsCode S.evalPts S.v k

/-- Definitional unfolding of `RSEncoding.code`. -/
theorem code_def (S : RSEncoding F n k) : S.code = TauCeti.grsCode S.evalPts S.v k := by
  rfl

/-- Weighted Vandermonde generator matrix `G(A, v)` of Definition 5 (`main.tex:187–195`). -/
def generatorMatrix (S : RSEncoding F n k) : Matrix (Fin k) (Fin n) F :=
  TauCeti.grsVandermonde S.evalPts S.v k

/-- Definitional unfolding of `RSEncoding.generatorMatrix`. -/
theorem generatorMatrix_def (S : RSEncoding F n k) :
    S.generatorMatrix = TauCeti.grsVandermonde S.evalPts S.v k := by
  rfl

/-- `S.generatorMatrix` generates `S.code`. -/
theorem isGeneratorMatrix (S : RSEncoding F n k) :
    S.code.IsGeneratorMatrix S.generatorMatrix :=
  TauCeti.isGeneratorMatrix_grsVandermonde S.evalPts S.v k

/-- `S.generatorMatrix` has full row rank (`LinearIndependent F`). -/
theorem linearIndependent_row (S : RSEncoding F n k) :
    LinearIndependent F S.generatorMatrix.row :=
  TauCeti.linearIndependent_row_grsVandermonde S.evalPts_injective S.v
    (by simpa only [Fintype.card_fin] using S.hkn)

/-- `S.code` is an MDS linear code of dimension `k`. -/
theorem isMDS (S : RSEncoding F n k) [DecidableEq F] : TauCeti.IsMDS S.code :=
  TauCeti.isMDS_grsCode S.evalPts_injective S.v S.hk1
    (by simpa only [Fintype.card_fin] using S.hkn)

/-- Message polynomial $f(x) = s + \sum_{j=1}^{k-1} a_j x^j$ from secret `s` and pads
`a : Fin (k - 1) → F` (`main.tex:196–199`). -/
def messagePoly (k : ℕ) (s : F) (a : Fin (k - 1) → F) : F[X] :=
  Polynomial.C s + ∑ j : Fin (k - 1), Polynomial.C (a j) * Polynomial.X ^ (j.val + 1)

/-- Definitional unfolding of `messagePoly`. -/
theorem messagePoly_def (k : ℕ) (s : F) (a : Fin (k - 1) → F) :
    messagePoly k s a =
      Polynomial.C s + ∑ j : Fin (k - 1), Polynomial.C (a j) * Polynomial.X ^ (j.val + 1) := by
  rfl

/-- Coefficient of `messagePoly` at index `0` is the secret `s`. -/
@[simp]
theorem coeff_messagePoly_zero (k : ℕ) (s : F) (a : Fin (k - 1) → F) :
    (messagePoly k s a).coeff 0 = s := by
  simp [messagePoly]

/-- Coefficient of `messagePoly` at `j.val + 1` is `a j`. -/
@[simp]
theorem coeff_messagePoly_succ (k : ℕ) (s : F) (a : Fin (k - 1) → F) (j : Fin (k - 1)) :
    (messagePoly k s a).coeff (j.val + 1) = a j := by
  rw [messagePoly, Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero j.val),
    zero_add, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hr
    have hne : j.val ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ j))

/-- `messagePoly k s a` lies in `Polynomial.degreeLT F k` whenever `1 ≤ k`. -/
theorem messagePoly_mem_degreeLT {k : ℕ} (hk : 1 ≤ k) (s : F) (a : Fin (k - 1) → F) :
    messagePoly k s a ∈ Polynomial.degreeLT F k := by
  rw [Polynomial.mem_degreeLT]
  refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hk)
  · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun j _ ↦ ?_
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr (Nat.add_lt_of_lt_sub j.isLt)

/-- Evaluating `messagePoly k s a` at `x : F`. -/
@[simp]
theorem eval_messagePoly (k : ℕ) (s : F) (a : Fin (k - 1) → F) (x : F) :
    (messagePoly k s a).eval x = s + ∑ j : Fin (k - 1), a j * x ^ (j.val + 1) := by
  rw [messagePoly, Polynomial.eval_add, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Secret vector `m = (s, a_1, ..., a_{k-1}) : Fin k → F` (`main.tex:196`). -/
def messageVec {k : ℕ} (hk : 1 ≤ k) (s : F) (a : Fin (k - 1) → F) : Fin k → F :=
  fun r ↦ if hr : r.val = 0 then s else a ⟨r.val - 1, by omega⟩

/-- RS secret encoding $c = (v_1 f(\alpha_1), \dots, v_n f(\alpha_n))$ (`main.tex:196`). -/
def encode (S : RSEncoding F n k) (s : F) (a : Fin (k - 1) → F) : Fin n → F :=
  fun i ↦ (S.v i : F) * (messagePoly k s a).eval (S.evalPts i)

/-- Definitional unfolding of `RSEncoding.encode`. -/
theorem encode_def (S : RSEncoding F n k) (s : F) (a : Fin (k - 1) → F) :
    S.encode s a = fun i ↦ (S.v i : F) * (messagePoly k s a).eval (S.evalPts i) := by
  rfl

/-- Matrix multiplication equivalence $c = m G$ (`main.tex:196`). -/
theorem encode_eq_vecMul (S : RSEncoding F n k) (s : F) (a : Fin (k - 1) → F) :
    S.encode s a = messageVec S.hk1 s a ᵥ* S.generatorMatrix := by
  ext i
  rw [encode, eval_messagePoly, Matrix.vecMul_apply, dotProduct]
  have hk_pos : 0 < k := S.hk1
  have hcast : ∀ (g : Fin k → F) (m_eq : k = (k - 1) + 1),
      (∑ r : Fin k, g r) =
        g ⟨0, hk_pos⟩ + ∑ j : Fin (k - 1), g ⟨j.val + 1, by omega⟩ := by
    intro g hm
    let e : Fin ((k - 1) + 1) ≃ Fin k := Fin.castOrderIso hm.symm |>.toEquiv
    rw [← e.sum_comp, Fin.sum_univ_succ]
    congr 1
  have h01 : k = (k - 1) + 1 := by omega
  rw [hcast (fun r ↦ messageVec S.hk1 s a r * S.generatorMatrix.col i r) h01]
  simp only [Matrix.col_apply, messageVec, ↓reduceDIte, generatorMatrix,
    TauCeti.grsVandermonde_apply, pow_zero, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Every RS encoding `S.encode s a` belongs to `S.code`. -/
theorem encode_mem_code (S : RSEncoding F n k) (s : F) (a : Fin (k - 1) → F) :
    S.encode s a ∈ S.code := by
  rw [code, TauCeti.mem_grsCode]
  exact ⟨messagePoly k s a, messagePoly_mem_degreeLT S.hk1 s a, fun _ ↦ rfl⟩

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Non-vacuity witness: over `ZMod 5`, there exists a `(4, 2)`-RS encoding setup. -/
theorem exists_rsEncoding_zmod_five : Nonempty (RSEncoding (ZMod 5) 4 2) := by
  refine ⟨⟨by decide, by decide,
    fun i ↦ Units.mk0 ((i.val + 1 : ℕ) : ZMod 5) (by fin_cases i <;> decide), ?_,
    fun _ ↦ 1⟩⟩
  intro i j h
  have hval : ((i.val + 1 : ℕ) : ZMod 5) = ((j.val + 1 : ℕ) : ZMod 5) := congrArg Units.val h
  revert i j hval
  decide

end RSEncoding

end CodingAndRS

/-! ### 3. McGill's Multivariate Mutual Information (Def. 6) -/

section McGillMMI

/-- McGill's multivariate mutual information (Def. 6, `main.tex:204–212`):
$$I_N(X_1; \dots; X_N) = \sum_{k=1}^N (-1)^{k-1} \sum_{|S| = k} h(S)$$
for any set function `h : Finset I → ℝ`. -/
def mcgillMMI {I : Type*} [Fintype I] (h : Finset I → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (Fintype.card I),
    (-1 : ℝ) ^ (k - 1) * ∑ S ∈ (Finset.univ : Finset I).powersetCard k, h S

/-- Definitional unfolding of `mcgillMMI`. -/
theorem mcgillMMI_def {I : Type*} [Fintype I] (h : Finset I → ℝ) :
    mcgillMMI h =
      ∑ k ∈ Finset.Icc 1 (Fintype.card I),
        (-1 : ℝ) ^ (k - 1) * ∑ S ∈ (Finset.univ : Finset I).powersetCard k, h S := by
  rfl

/-- Sum over nonempty subsets formulation of `mcgillMMI`:
`mcgillMMI h = ∑ S with S.Nonempty, (-1) ^ (S.card - 1) * h S`. -/
theorem mcgillMMI_eq_sum_nonempty {I : Type*} [Fintype I] (h : Finset I → ℝ) :
    mcgillMMI h =
      ∑ S ∈ (Finset.univ : Finset (Finset I)).filter Finset.Nonempty,
        (-1 : ℝ) ^ (S.card - 1) * h S := by
  classical
  rw [mcgillMMI_def]
  have hpush : ∀ k ∈ Finset.Icc 1 (Fintype.card I),
      (-1 : ℝ) ^ (k - 1) * ∑ S ∈ (Finset.univ : Finset I).powersetCard k, h S =
        ∑ S ∈ (Finset.univ : Finset I).powersetCard k, (-1 : ℝ) ^ (S.card - 1) * h S := by
    intro k _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hpush, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨k, hk, hSk⟩
      exact Finset.card_pos.mp (hSk ▸ hk.1)
    · intro hne
      exact ⟨S.card, ⟨Finset.card_pos.mpr hne, S.card_le_univ⟩, rfl⟩
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun S h1 h2 ↦ ?_
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

/-- McGill's MMI of a measure `μ` on a finite product space `∀ i : I, α i`. -/
def mcgillMMIMeasure {I : Type*} [Fintype I] {α : I → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] (μ : MeasureTheory.Measure (∀ i : I, α i)) :
    ℝ :=
  mcgillMMI (subsetEntropyReal μ)

/-- Definitional unfolding of `mcgillMMIMeasure`. -/
theorem mcgillMMIMeasure_def {I : Type*} [Fintype I] {α : I → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (μ : MeasureTheory.Measure (∀ i : I, α i)) :
    mcgillMMIMeasure μ = mcgillMMI (subsetEntropyReal μ) := by
  rfl

/-- McGill's MMI of a joint PMF `P` on `∀ i : I, α i` (using discrete measurable space `⊤`). -/
def mcgillMMIPMF {I : Type*} [Fintype I] {α : I → Type*}
    [∀ i, Fintype (α i)] (P : PMF (∀ i : I, α i)) : ℝ :=
  let _ : ∀ i, MeasurableSpace (α i) := fun _ ↦ ⊤
  mcgillMMI (subsetEntropyReal P.toMeasure)

/-- Definitional unfolding of `mcgillMMIPMF`. -/
theorem mcgillMMIPMF_def {I : Type*} [Fintype I] {α : I → Type*}
    [∀ i, Fintype (α i)] (P : PMF (∀ i : I, α i)) :
    mcgillMMIPMF P =
      let _ : ∀ i, MeasurableSpace (α i) := fun _ ↦ ⊤
      mcgillMMI (subsetEntropyReal P.toMeasure) := by
  rfl

private lemma sum_powerset_alt {I : Type*} [Fintype I] (hI : 1 ≤ Fintype.card I) :
    (∑ S ∈ (Finset.univ : Finset I).powerset, (-1 : ℝ) ^ S.card) = 0 := by
  have h := (Finset.prod_one_add (s := (Finset.univ : Finset I)) (f := fun _ ↦ (-1 : ℝ))).symm
  simp only [add_neg_cancel, Finset.prod_const, Finset.card_univ] at h
  have hne : Fintype.card I ≠ 0 := Nat.ne_of_gt hI
  simpa [zero_pow hne] using h

/-- Bridge between McGill's MMI and Yeung's top $I$-measure atom (`iMeasureAtom`): whenever
`1 ≤ Fintype.card I` and `h ∅ = 0`, `mcgillMMI h = iMeasureAtom h Finset.univ`. -/
theorem mcgillMMI_eq_iMeasureAtom {I : Type*} [Fintype I] [DecidableEq I] (hI : 1 ≤ Fintype.card I)
    {h : Finset I → ℝ} (h0 : h ∅ = 0) :
    mcgillMMI h = iMeasureAtom h Finset.univ := by
  rw [iMeasureAtom_def, mcgillMMI_eq_sum_nonempty]
  have hbij : ∑ T ∈ (Finset.univ : Finset I).powerset,
      (-1 : ℝ) ^ ((Finset.univ : Finset I).card - T.card) *
        (h Finset.univ - h (Finset.univ \ T)) =
      ∑ S ∈ (Finset.univ : Finset I).powerset, (-1 : ℝ) ^ S.card * (h Finset.univ - h S) := by
    refine Finset.sum_bij (fun T _ ↦ Finset.univ \ T) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
    · intro T₁ _ T₂ _ heq
      have := congrArg (fun X : Finset I ↦ Finset.univ \ X) heq
      simpa using this
    · intro S _
      refine ⟨Finset.univ \ S, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      simp
    · intro T hT
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT)]
  rw [hbij]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_powerset_alt hI, zero_mul,
    zero_sub]
  have hsplit : (Finset.univ : Finset I).powerset =
      insert ∅ ((Finset.univ : Finset (Finset I)).filter Finset.Nonempty) := by
    ext S
    simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and, true_iff]
    exact S.eq_empty_or_nonempty
  have hnot : (∅ : Finset I) ∉ (Finset.univ : Finset (Finset I)).filter Finset.Nonempty := by simp
  rw [hsplit, Finset.sum_insert hnot, Finset.card_empty, h0, mul_zero, zero_add,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.mem_filter.mp hS).2
  have hpow : (-1 : ℝ) ^ S.card = -((-1 : ℝ) ^ (S.card - 1)) := by
    conv_lhs => rw [show S.card = (S.card - 1) + 1 by omega, pow_succ]
    ring
  rw [hpow]
  ring

end McGillMMI

end Papers.arxiv_2512_18025

end
