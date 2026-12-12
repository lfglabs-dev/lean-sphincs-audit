module

public import Batteries.Data.List.Basic
import all Batteries.Data.List.Basic

@[expose] public section

namespace Bridge.Subroutines.ToChunksLemmas

private theorem toChunks_go {α : Type} (n : Nat) (hn : 0 < n) : ∀ (xs : List α) (acc₁ : Array α)
    (acc₂ : Array (List α)), acc₁.size ≤ n →
    List.toChunks.go n xs acc₁ acc₂ =
      acc₂.toList ++ (acc₁.toList ++ xs.take (n - acc₁.size)) ::
        List.toChunks n (xs.drop (n - acc₁.size))
  | [], acc₁, acc₂, _ => by simp [List.toChunks.go, List.toChunks]
  | x :: xs, acc₁, acc₂, h => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [List.toChunks.go]
      split
      · next heq =>
        have heq' : acc₁.size = k + 1 := by simpa using heq
        rw [toChunks_go (k + 1) hn xs _ _ (by simp)]
        rw [heq', Nat.sub_self, List.take_zero, List.drop_zero, List.toChunks,
          toChunks_go (k + 1) hn xs #[x] #[] (by simp)]
        · simp
        · exact Nat.succ_ne_zero k
      · next hne =>
        have hne' : acc₁.size ≠ k + 1 := by simpa using hne
        rw [toChunks_go (k + 1) hn xs _ _ (by simp; omega)]
        obtain ⟨j, hj⟩ : ∃ j, k + 1 - acc₁.size = j + 1 := ⟨k - acc₁.size, by omega⟩
        have hj' : k + 1 - (acc₁.size + 1) = j := by omega
        simp [hj, hj']

theorem toChunks_eq_cons {α : Type} (n : Nat) (hn : 0 < n) (l : List α) (hl : l ≠ []) :
    l.toChunks n = l.take n :: (l.drop n).toChunks n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    rw [List.toChunks, toChunks_go (k + 1) hn xs #[x] #[] (by simp)]
    · simp
    · exact Nat.succ_ne_zero k

theorem toChunks_mul {α : Type} (n : Nat) (hn : 0 < n) : ∀ (c : Nat) (l : List α), l.length = c * n →
    l.toChunks n = (List.range c).map fun i => (l.drop (i * n)).take n
  | 0, l, hl => by
      obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      simp [List.toChunks]
  | c + 1, l, hl => by
      have hne : l ≠ [] := by
        rintro rfl
        simp only [List.length_nil, Nat.succ_mul] at hl
        omega
      rw [toChunks_eq_cons n hn l hne, toChunks_mul n hn c (l.drop n) (by
        rw [List.length_drop, hl, Nat.succ_mul, Nat.add_sub_cancel]), List.range_succ_eq_map]
      simp [List.drop_drop, Nat.succ_mul, Nat.add_comm]

end Bridge.Subroutines.ToChunksLemmas
