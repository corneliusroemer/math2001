.. _induction_intro:

Introduction
------------

.. _first_induction_example:

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`n` be a natural number.  Show that :math:`2 ^n\ge n+1`.

.. admonition:: Solution

   We prove this by induction on :math:`n`.  The base case, :math:`2^0\geq 0+1`, is clear.

   Suppose now that for some natural number :math:`k`, it is true that :math:`2 ^k\ge k+1`.  Then

   .. math::

      2^{k+1} &=  2 \cdot 2^k \\
      &\ge 2(k+1)\\
      &=(k+1+1) + k\\
      &\geq k+1+1.

In Lean, the tactic ``simple_induction`` will set up an induction proof.  Here, before the line
``simple_induction n with k IH``, the goal state displays a single goal,

.. code-block:: text

   n : ℕ
   ⊢ 2 ^ n ≥ n + 1

and after the tactic is used the goal state displays two goals, one for the base case and one for
the inductive step.

.. code-block:: text

   ⊢ 2 ^ 0 ≥ 0 + 1

   k : ℕ
   IH : 2 ^ k ≥ k + 1
   ⊢ 2 ^ (k + 1) ≥ k + 1 + 1

Here is the full proof in Lean.

.. code-block:: lean

   example (n : ℕ) : 2 ^ n ≥ n + 1 := by
     simple_induction n with k IH
     · -- base case
       numbers
     · -- inductive step
       calc 2 ^ (k + 1) = 2 * 2 ^ k := by ring
         _ ≥ 2 * (k + 1) := by rel [IH]
         _ = (k + 1 + 1) + k := by ring
         _ ≥ k + 1 + 1 := by extra

Example
~~~~~~~

.. admonition:: Theorem

   Let :math:`n` be a natural number.  Then :math:`n` is either even or odd.

(Compare :numref:`Example %s <even_or_odd>`, :numref:`Example %s <even_or_odd_proof>`.)

.. admonition:: Proof

   We prove this by induction on :math:`n`.

   The base case is to show that 0 is either even or odd.  We will show that it is even.  Indeed,
   :math:`0=2\cdot 0`.

   Suppose now that for some natural number :math:`k`, it is true that :math:`k` is either even or
   odd.

   **Case 1** (:math:`k` is even): Then there exists a natural number :math:`x` such that :math:`k=2x`, and
   so :math:`k+1 = 2x+1`, so :math:`k+1` is odd.

   **Case 2** (:math:`k` is odd): Then there exists a natural number :math:`x` such that :math:`k=2x+1`,
   and

   .. math::

      k+1 &=  (2x+1)+1 \\
      &= 2(x+1),

   so :math:`k+1` is even.

Here is the outline of this argument in Lean.  Fill in the sorries.

.. code-block:: lean

   example (n : ℕ) : Even n ∨ Odd n := by
     simple_induction n with k IH
     · -- base case
       sorry
     · -- inductive step
       obtain ⟨x, hx⟩ | ⟨x, hx⟩ := IH
       · sorry
       · sorry

.. _modeq_pow_proof:

Example
~~~~~~~

.. admonition:: Theorem

   Let :math:`a, b, d` be integers, and suppose that :math:`a\equiv b \mod d`.  Let :math:`n` be a
   natural number.  Then  :math:`a^n\equiv b ^ n \mod d`.

This is the power rule for modular arithmetic, the lemma ``Int.modEq.pow``, which we stated without
proof in :numref:`Example %s <modeq_pow>`.  It is one of the lemmas which are bundled together to
form the tactic ``rel``'s capability for modular arithmetic.

.. admonition:: Proof

   We prove this by induction on :math:`n`.

   We first note that :math:`a^0-b^0 = d\cdot 0`, so :math:`d\mid a^0-b^0`, so
   :math:`a^0\equiv b ^ 0 \mod d`. This is the base case.

   Now, let :math:`k` be a natural number, and suppose that  :math:`a^k\equiv b ^ k \mod d`.  Then
   there exists an integer :math:`x` such that :math:`a^k- b ^ k =dx`. Also, by hypothesis,
   :math:`a\equiv b \mod d`, so there exists an integer :math:`y` such that :math:`a-b=dy`.  We then
   have

   .. math::

      a^{k+1}-b^{k+1} &= a(a^k-b^k)+b^k(a-b) \\
      &= a(dx) +b^k(dy)\\
      &=d(ax+b^ky),

   so :math:`d\mid a^{k+1}-b^{k+1}`, so :math:`a^{k+1}\equiv b ^ {k+1} \mod d`.

Write out this proof in Lean.

.. code-block:: lean

   example {a b d : ℤ} (h : a ≡ b [ZMOD d]) (n : ℕ) : a ^ n ≡ b ^ n [ZMOD d] := by
     sorry

.. _induction_alternating_congruence:

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`n` be a natural number.  Show that :math:`4^n` is congruent to either :math:`1` or
   :math:`4` modulo 15.

.. admonition:: Solution

   We prove this by induction on :math:`n`.  First, :math:`4^0=1`, so :math:`4^0\equiv 1\mod 15`.

   Now, let :math:`k` be a natural number, and suppose that we know that :math:`4^k` is congruent to
   either :math:`1` or :math:`4` modulo 15.

   **Case 1** (:math:`4^k\equiv 1\mod 15`): Then

   .. math::

      4^{k+1}&=4\cdot 4^{k}\\
      &\equiv 4 \cdot 1\mod 15\\
      &=4.

   **Case 2** (:math:`4^k\equiv 4\mod 15`): Then

   .. math::

      4^{k+1}&=4\cdot 4^{k}\\
      &\equiv 4 \cdot 4\mod 15\\
      &=15\cdot 1+1\\
      &\equiv 1\mod 15.

.. code-block:: lean

   example (n : ℕ) : 4 ^ n ≡ 1 [ZMOD 15] ∨ 4 ^ n ≡ 4 [ZMOD 15] := by
     simple_induction n with k IH
     · -- base case
       left
       numbers
     · -- inductive step
       obtain hk | hk := IH
       · right
         calc (4:ℤ) ^ (k + 1) = 4 * 4 ^ k := by ring
           _ ≡ 4 * 1 [ZMOD 15] := by rel [hk]
           _ = 4 := by numbers
       · left
         calc (4:ℤ) ^ (k + 1) = 4 * 4 ^ k := by ring
           _ ≡ 4 * 4 [ZMOD 15] := by rel [hk]
           _ = 15 * 1 + 1 := by numbers
           _ ≡ 1 [ZMOD 15] := by extra

.. _induction_starting_point:

Example
~~~~~~~

We can also use induction to prove results about all natural numbers greater than a given number.
We just start the induction at that number.

.. admonition:: Problem

   Let :math:`n` be a natural number greater than or equal to 2.  Show that :math:`3 ^n\ge 2^n+5`.

.. admonition:: Solution

   We prove this by induction on :math:`n`, starting at 2.  The base case, :math:`3^2\geq 2^2+5`, is
   clear.

   Suppose now that for some natural number :math:`k\geq 2`, it is true that :math:`3 ^k\ge 2^k+5`.  Then

   .. math::

      3^{k+1} &=  2 \cdot 3^k + 3^k\\
      &\ge 2(2^k+5)+3^k\\
      &=2^{k+1}+5+(5+3^k)\\
      &\geq 2^{k+1}+5.

In Lean, the tactic ``induction_from_starting_point`` will set up an induction proof starting at a
given point.

.. code-block:: lean

   example {n : ℕ} (hn : 2 ≤ n) : (3:ℤ) ^ n ≥ 2 ^ n + 5 := by
     induction_from_starting_point n, hn with k hk IH
     · -- base case
       numbers
     · -- inductive step
       calc (3:ℤ) ^ (k + 1) = 2 * 3 ^ k + 3 ^ k := by ring
         _ ≥ 2 * (2 ^ k + 5) + 3 ^ k := by rel [IH]
         _ = 2 ^ (k + 1) + 5 + (5 + 3 ^ k) := by ring
         _ ≥ 2 ^ (k + 1) + 5 := by extra

Example
~~~~~~~

Induction from a nonzero starting point is a particularly useful technique for "sufficiently large"
problems.

.. admonition:: Problem

   Show that for all sufficiently large natural numbers :math:`n`, :math:`2^n\geq n^2`.

.. admonition:: Solution

   We will show this for all natural numbers :math:`n\geq 4`.

   We prove this by induction on :math:`n`, starting at 4.  The base case, :math:`2^4\geq 4^2`, is
   clear.

   Suppose now that for some natural number :math:`k\geq 4`, it is true that :math:`2 ^k\ge k^2`.
   Then

   .. math::

      2^{k+1}&=2\cdot 2^k\\
      &\geq 2k^2\\
      &=k^2+k\cdot k\\
      &\geq k^2+4k\\
      &=k^2+2k+2k\\
      &\geq k^2+2k+2\cdot 4\\
      &=(k+1)^2+7\\
      &\geq (k+1)^2.

Here is the outline of this argument in Lean.  Fill in the sorries.

.. code-block:: lean

   example : forall_sufficiently_large n : ℕ, 2 ^ n ≥ n ^ 2 := by
     dsimp
     use 4
     intro n hn
     induction_from_starting_point n, hn with k hk IH
     · -- base case
       sorry
     · -- inductive step
       sorry

Exercises
~~~~~~~~~

1. Let :math:`n` be a natural number.  Show that :math:`3 ^n\ge n^2+n+1`.

   .. code-block:: lean

      example (n : ℕ) : 3 ^ n ≥ n ^ 2 + n + 1 := by
        sorry

2. Let :math:`a\geq -1` be a real number, and let :math:`n` be a natural number.  Show that
   :math:`(1+a)^n\ge 1+na`.

   This fact is known as *Bernoulli's inequality*.

   .. code-block:: lean

      example {a : ℝ} (ha : -1 ≤ a) (n : ℕ) : (1 + a) ^ n ≥ 1 + n * a := by
        sorry

3. Let :math:`n` be a natural number.  Show that :math:`5^n` is congruent to either :math:`1` or
   :math:`5` modulo 8.

   .. code-block:: lean

      example (n : ℕ) : 5 ^ n ≡ 1 [ZMOD 8] ∨ 5 ^ n ≡ 5 [ZMOD 8] := by
        sorry

4. Let :math:`n` be a natural number.  Show that :math:`6^n` is congruent to either :math:`1` or
   :math:`6` modulo 7.

   .. code-block:: lean

      example (n : ℕ) : 6 ^ n ≡ 1 [ZMOD 7] ∨ 6 ^ n ≡ 6 [ZMOD 7] := by
        sorry

5. Let :math:`n` be a natural number.  Show that :math:`4^n` is congruent to :math:`1`, :math:`2`
   or :math:`4` modulo 7.

   .. code-block:: lean

      example (n : ℕ) :
          4 ^ n ≡ 1 [ZMOD 7] ∨ 4 ^ n ≡ 2 [ZMOD 7] ∨ 4 ^ n ≡ 4 [ZMOD 7] := by
        sorry

6. Show that for all natural numbers :math:`n` sufficiently large, :math:`3^n\geq 2^n+100`.

   .. code-block:: lean

      example : forall_sufficiently_large n : ℕ, (3:ℤ) ^ n ≥ 2 ^ n + 100 := by
        dsimp
        sorry

7. Show that for all natural numbers :math:`n` sufficiently large, :math:`2^n\geq n^2+4`.

   .. code-block:: lean

      example : forall_sufficiently_large n : ℕ, 2 ^ n ≥ n ^ 2 + 4 := by
        dsimp
        sorry

8. Show that for all natural numbers :math:`n` sufficiently large, :math:`2^n\geq n^3`.

   .. code-block:: lean

      example : forall_sufficiently_large n : ℕ, 2 ^ n ≥ n ^ 3 := by
        dsimp
        sorry

9. Let :math:`a` be an odd natural number.  Show by induction that for all natural numbers
   :math:`n`, the natural number :math:`a^n` is odd.

   Also deduce that for all natural numbers :math:`a` and :math:`n`, if :math:`a^n` is even then
   :math:`a` is even.  (This part is not an induction problem.)

   .. code-block:: lean

      theorem Odd.pow {a : ℕ} (ha : Odd a) (n : ℕ) : Odd (a ^ n) := by
        sorry

      theorem Nat.even_of_pow_even {a n : ℕ} (ha : Even (a ^ n)) : Even a := by
        sorry
