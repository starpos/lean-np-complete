module

meta import NPComplete.Meta.ApiLayer
public import NPComplete.SAT.ThreeSAT
public import NPComplete.BitEncoding
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.List.Flatten

/-!
# Bit encoding of `ThreeCNF` and `ValidThreeCNF`

The prefix-free encoding makes the size of a 3-CNF instance explicit as a bit list. Its length
bounds both the declared variable count and the clause count, so size estimates in those parameters
can be expressed in terms of the encoded input length. The bounded-instance proof is a proposition,
so `ValidThreeCNF.encode` uses the same encoding as the underlying formula.
-/

@[expose] public section

namespace NPComplete.SAT

open NPComplete.BitEncoding
  (Bits encodeNat encodeList encodeList_length_ge encodeNat_append_inj encodeList_append_inj
   encodeNat_length)

/-- Encode a `Literal` as a polarity bit (`pos` → `false`, `neg` → `true`) followed by the
    variable index. -/
@[stable_api] def encodeLiteral : Literal → Bits
  | Literal.pos i => false :: encodeNat i
  | Literal.neg i => true :: encodeNat i

@[construction_api] lemma encodeLiteral_length_eq (l : Literal) :
    (encodeLiteral l).length = l.var + 2 := by
  cases l <;> simp [encodeLiteral, encodeNat_length, Literal.var]

@[construction_api] lemma encodeLiteral_ends_true (l : Literal) :
    ∃ xs, encodeLiteral l = xs ++ [true] := by
  have hn (n : ℕ) : ∃ xs, encodeNat n = xs ++ [true] := by
    induction n with
    | zero => exact ⟨[], rfl⟩
    | succ n ih =>
      obtain ⟨xs, hxs⟩ := ih
      exact ⟨false :: xs, by simp [NPComplete.BitEncoding.encodeNat_succ, hxs]⟩
  cases l with
  | pos n =>
    obtain ⟨xs, hxs⟩ := hn n
    exact ⟨false :: xs, by simp [encodeLiteral, hxs]⟩
  | neg n =>
    obtain ⟨xs, hxs⟩ := hn n
    exact ⟨true :: xs, by simp [encodeLiteral, hxs]⟩

lemma encodeLiteral_append_inj {a b : Literal} {xs ys : Bits}
    (h : encodeLiteral a ++ xs = encodeLiteral b ++ ys) : a = b ∧ xs = ys := by
  cases a <;> cases b <;> simp only [encodeLiteral, List.cons_append, List.cons.injEq] at h
  · obtain ⟨heq, htail⟩ := encodeNat_append_inj h.2
    exact ⟨by rw [heq], htail⟩
  · exact absurd h.1 (by simp)
  · exact absurd h.1 (by simp)
  · obtain ⟨heq, htail⟩ := encodeNat_append_inj h.2
    exact ⟨by rw [heq], htail⟩

/-- Encode a `ThreeClause` as the concatenation of its three literal encodings — fixed arity, so
    no length prefix is needed (unlike `encodeList`). -/
@[stable_api] def encodeThreeClause (c : ThreeClause) : Bits :=
  encodeLiteral c.l1 ++ encodeLiteral c.l2 ++ encodeLiteral c.l3

lemma encodeThreeClause_append_inj {a b : ThreeClause} {xs ys : Bits}
    (h : encodeThreeClause a ++ xs = encodeThreeClause b ++ ys) : a = b ∧ xs = ys := by
  simp only [encodeThreeClause, List.append_assoc] at h
  obtain ⟨h1, hrest⟩ := encodeLiteral_append_inj h
  obtain ⟨h2, hrest⟩ := encodeLiteral_append_inj hrest
  obtain ⟨h3, htail⟩ := encodeLiteral_append_inj hrest
  refine ⟨?_, htail⟩
  cases a; cases b; simp_all

/-- Encode a `ThreeCNF` as `numVars` followed by the length-prefixed list of clause encodings. -/
@[stable_api] def encodeThreeCNF (f : ThreeCNF) : Bits :=
  encodeNat f.numVars ++ encodeList encodeThreeClause f.clauses

/-- Expose the variable and clause count headers and the clause payload without unfolding
`encodeList`. -/
@[stable_api] lemma encodeThreeCNF_eq (f : ThreeCNF) :
    encodeThreeCNF f = encodeNat f.numVars ++
      (encodeNat f.clauses.length ++ f.clauses.flatMap encodeThreeClause) := by
  rw [encodeThreeCNF.eq_1, encodeList.eq_1, List.flatMap_def]

lemma encodeThreeCNF_append_inj {a b : ThreeCNF} {xs ys : Bits}
    (h : encodeThreeCNF a ++ xs = encodeThreeCNF b ++ ys) : a = b ∧ xs = ys := by
  simp only [encodeThreeCNF, List.append_assoc] at h
  obtain ⟨h1, hrest⟩ := encodeNat_append_inj h
  obtain ⟨h2, htail⟩ := encodeList_append_inj
    (fun {_ _ _ _} h => encodeThreeClause_append_inj h) hrest
  refine ⟨?_, htail⟩
  cases a; cases b; simp_all

lemma encodeThreeCNF_injective : Function.Injective encodeThreeCNF := by
  intro a b h
  exact (encodeThreeCNF_append_inj (xs := []) (ys := []) (by simpa using h)).1

/-- `encodeThreeCNF`'s two length contributors (`encodeNat numVars`'s prefix, `encodeList`'s
    length-prefix) both lower-bound the total, giving a two-for-one bound useful for converting
    a `numVars`/`clauses.length`-indexed polynomial into one indexed by the encoding length. -/
@[construction_api] lemma encodeThreeCNF_numVars_add_clauses_length_le (f : ThreeCNF) :
    f.numVars + f.clauses.length ≤ (encodeThreeCNF f).length := by
  unfold encodeThreeCNF
  simp only [List.length_append]
  have h1 := encodeNat_length f.numVars
  have h2 := encodeList_length_ge encodeThreeClause f.clauses
  omega

/-- The unary `numVars` header alone gives the bound, which lets a size estimate in `numVars` be
    stated against the encoded input length. -/
@[construction_api] lemma encodeThreeCNF_numVars_succ_le (f : ThreeCNF) :
    f.numVars + 1 ≤ (encodeThreeCNF f).length := by
  unfold encodeThreeCNF
  simp only [List.length_append]
  have h := encodeNat_length f.numVars
  omega

/-- The unary clause-count header alone gives the bound, which lets a size estimate in the clause
    count be stated against the encoded input length. -/
@[construction_api] lemma encodeThreeCNF_clauseCount_succ_le (f : ThreeCNF) :
    f.clauses.length + 1 ≤ (encodeThreeCNF f).length := by
  unfold encodeThreeCNF
  simp only [List.length_append]
  have h1 := encodeNat_length f.numVars
  have h2 := encodeList_length_ge encodeThreeClause f.clauses
  omega

/-- Every encoded clause has at least six bits: three literals, each a polarity bit plus a
    non-empty unary index. -/
lemma encodeThreeClause_length_ge6 (c : ThreeClause) : 6 ≤ (encodeThreeClause c).length := by
  unfold encodeThreeClause encodeLiteral
  cases c.l1 <;> cases c.l2 <;> cases c.l3 <;>
    simp [encodeNat_length] <;> omega

/-- `encodeThreeCNF`'s length is at least `numVars + 7 * clauses.length + 2`, with no
    `ValidThreeCNF` hypothesis: the unary headers contribute `numVars + clauses.length + 2` bits,
    and each clause contributes at least six more. -/
@[construction_api] lemma encodeThreeCNF_length_ge (f : ThreeCNF) :
    f.numVars + 7 * f.clauses.length + 2 ≤ (encodeThreeCNF f).length := by
  unfold encodeThreeCNF encodeList
  simp only [List.length_append]
  have h1 := encodeNat_length f.numVars
  have h2 := encodeNat_length f.clauses.length
  have h3 : f.clauses.length * 6 ≤ (f.clauses.map encodeThreeClause).flatten.length := by
    simpa using (List.length_nsmul_le_sum
      ((f.clauses.map encodeThreeClause).map List.length) 6 (by
        intro l hl
        obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hl
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hxs
        exact encodeThreeClause_length_ge6 c))
  omega

/-- Encode a `ValidThreeCNF`: the `Bounded` proof carries no data, so this is just
    `encodeThreeCNF` on the underlying formula. -/
@[stable_api] def ValidThreeCNF.encode (f : ValidThreeCNF) : Bits := encodeThreeCNF f.1

/-- The boundedness proof does not contribute to the encoding. -/
@[stable_api] lemma ValidThreeCNF.encode_eq (f : ValidThreeCNF) :
    f.encode = encodeThreeCNF f.1 := by
  rw [ValidThreeCNF.encode.eq_1]

@[stable_api] lemma ValidThreeCNF.encode_injective : Function.Injective ValidThreeCNF.encode := by
  intro a b h
  exact Subtype.ext (encodeThreeCNF_injective h)

end NPComplete.SAT
