.. _two_step_induction:

Two-step induction
------------------

Example
~~~~~~~

In the last section we studied recursively defined sequences in which each term is constructed from
the previous term.  But it is also possible to define a sequence recursively with reliance on several
previous terms.

For example, here is a sequence defined recursively in terms of the two previous terms.

.. math::

   a_0&=2\\
   a_1&=1\\
   \text{for }n:\mathbb{N},\quad a_{n+2}&=a_{n+1}+2a_n.

Notice that since the recurrence relation depends on two previous terms, we need to give two
concrete values of the sequence (:math:`a_0=2` and :math:`a_1=1`) to start with.

The first few terms of this sequence are

.. math::

   a_0&=2\\
   a_1&=1\\
   a_2&=a_1+2a_0\\
   &=1+2\cdot 2\\
   &=5\\
   a_3&=a_2+2a_1\\
   &=5+2\cdot 1\\
   &=7\\
   a_4&=a_3+2a_2\\
   &=7+2\cdot 5\\
   &=17

In Lean, we would define this sequence as

.. code-block:: lean

   def a : ℕ → ℤ
     | 0 => 2
     | 1 => 1
     | n + 2 => a (n + 1) + 2 * a n

and, as in the previous section, Lean will calculate for us any term of the sequence:

.. code-block:: lean

   #eval a 5 -- infoview displays `31`

Compute several more terms of the sequence, either on paper or with Lean's help.  You will start to
see a pattern: every term of the sequence differs by one from a power of two.  We can prove this
pattern by induction.

.. admonition:: Problem

   Prove that for all natural numbers :math:`n`, :math:`a_n=2^n+(-1)^n`.

In the proof below, notice that there are *two* base cases and *two* inductive hypotheses.  Think
about why.

.. admonition:: Solution

   We prove this by induction on :math:`n`.

   We have that

   .. math::

      a_0&=2\\
      &=2^0+(-1)^0

   and

   .. math::

      a_1&=1\\
      &=2^1+(-1)^1.

   Now let :math:`k` be a natural number and suppose that :math:`a_k=2^k+(-1)^k` and
   :math:`a_{k+1}=2^{k+1}+(-1)^{k+1}`.  Then

   .. math::

      a_{k+2}&=a_{k+1}+2a_k\\
        &=(2^{k+1}+(-1)^{k+1})+2(2^k+(-1)^k)\\
        &=(2\cdot 2^{k}-(-1)^{k})+(2\cdot 2^k+2\cdot (-1)^k)\\
        &=2^2\cdot 2^{k}+(-1)^2\cdot (-1)^{k}\\
        &=2^{k+2}+(-1)^{k+2}.

The first two steps (using the recurrence relation and the inductive hypotheses) of the main
calculation are fairly fixed, but you might have more or fewer lines of endgame depending on your
facility with exponent rules and mental arithmetic.  Lean can do it all in one line!

We use the Lean tactic ``two_step_induction`` for this kind of induction with two base cases and two
inductive hypotheses.

.. code-block:: lean

   example (n : ℕ) : a n = 2 ^ n + (-1) ^ n := by
     two_step_induction n with k IH1 IH2
     . calc a 0 = 2 := by rw [a]
         _ = 2 ^ 0 + (-1) ^ 0 := by numbers
     . calc a 1 = 1 := by rw [a]
         _ = 2 ^ 1 + (-1) ^ 1 := by numbers
     calc
       a (k + 2)
         = a (k + 1) + 2 * a k := by rw [a]
       _ = (2 ^ (k + 1) + (-1) ^ (k + 1)) + 2 * (2 ^ k + (-1) ^ k) := by rw [IH1, IH2]
       _ = (2 : ℤ) ^ (k + 2) + (-1) ^ (k + 2) := by ring

Example
~~~~~~~

.. admonition:: Problem

   Prove that for all natural numbers :math:`m\geq 1`, :math:`a_m` is congruent to either 1 or 5
   modulo 6.

.. admonition:: Solution

   We will prove a more precise result than stated, namely that for all natural numbers
   :math:`n\geq 1`, either

   * :math:`a_n\equiv 1\mod 6` and :math:`a_{n+1}\equiv 5\mod 6`, or
   * :math:`a_n\equiv 5\mod 6` and :math:`a_{n+1}\equiv 1\mod 6`.

   We prove this by induction on :math:`n`.

   For the base case, :math:`n=1`, notice that :math:`a_1=1` and :math:`a_2=5`, so
   :math:`a_1\equiv 1\mod 6` and :math:`a_2\equiv 5\mod 6`.

   For the inductive step, let :math:`k` be a natural number and suppose that either

   * :math:`a_k\equiv 1\mod 6` and :math:`a_{k+1}\equiv 5\mod 6`, or
   * :math:`a_k\equiv 5\mod 6` and :math:`a_{k+1}\equiv 1\mod 6`.

   **Case 1** (:math:`a_k\equiv 1\mod 6` and :math:`a_{k+1}\equiv 5\mod 6`): Then

   .. math::

      a_{k+2}&=a_{k+1}+2a_k\\
      &\equiv 5+2\cdot 1\mod 6\\
      &=6\cdot 1+1\\
      &\equiv 1\mod 6.

   **Case 2** (:math:`a_k\equiv 5\mod 6` and :math:`a_{k+1}\equiv 1\mod 6`): Then

   .. math::

      a_{k+2}&=a_{k+1}+2a_k\\
      &\equiv 1+2\cdot 5\mod 6\\
      &=6\cdot 1+5\\
      &\equiv 5\mod 6.

It may not be clear to you exactly why these calculations are what's needed to solve the problem.
There is also quite a bit of low-level logical manipulation happening, without being called out
directly in the text.  The Lean proof below may make some of these logical manipulations more
apparent to you.

.. code-block:: lean

   example {m : ℕ} (hm : 1 ≤ m) : a m ≡ 1 [ZMOD 6] ∨ a m ≡ 5 [ZMOD 6] := by
     have H : ∀ n : ℕ, 1 ≤ n →
         (a n ≡ 1 [ZMOD 6] ∧ a (n + 1) ≡ 5 [ZMOD 6])
       ∨ (a n ≡ 5 [ZMOD 6] ∧ a (n + 1) ≡ 1 [ZMOD 6])
     · intro n hn
       induction_from_starting_point n, hn with k hk IH
       · left
         constructor
         calc a 1 = 1 := by rw [a]
           _ ≡ 1 [ZMOD 6] := by extra
         calc a (1 + 1) = 1 + 2 * 2 := by rw [a, a, a]
           _ = 5 := by numbers
           _ ≡ 5 [ZMOD 6] := by extra
       · obtain ⟨IH1, IH2⟩ | ⟨IH1, IH2⟩ := IH
         · right
           constructor
           · apply IH2
           calc a (k + 1 + 1) = a (k + 1) + 2 * a k := by rw [a]
             _ ≡ 5 + 2 * 1 [ZMOD 6] := by rel [IH1, IH2]
             _ = 6 * 1 + 1 := by numbers
             _ ≡ 1 [ZMOD 6] := by extra
         · left
           constructor
           · apply IH2
           calc a (k + 1 + 1) = a (k + 1) + 2 * a k := by rw [a]
             _ ≡ 1 + 2 * 5 [ZMOD 6] := by rel [IH1, IH2]
             _ = 6 * 1 + 5 := by numbers
             _ ≡ 5 [ZMOD 6] := by extra
     obtain ⟨H1, H2⟩ | ⟨H1, H2⟩ := H m hm
     · left
       apply H1
     · right
       apply H1

.. _fibonacci:

Example
~~~~~~~

The most famous example of a sequence defined recursively in terms of its two previous values is the
*Fibonacci sequence*: each term is the sum of the two previous.

.. math::

   F_0&=1\\
   F_1&=1\\
   \text{for }n:\mathbb{N},\quad F_{n+2}&=F_{n+1}+F_n.

.. code-block:: lean

   def F : ℕ → ℤ
     | 0 => 1
     | 1 => 1
     | n + 2 => F (n + 1) + F n

Work out the first 10 terms, on paper or with Lean's help.

.. admonition:: Problem

   Show that the Fibonacci sequence :math:`(F_n)` satisfies: for all natural numbers :math:`n`,
   :math:`F_n \le 2^n`.

.. admonition:: Solution

   We prove this by induction on :math:`n`.

   For :math:`n=0`, we have that

   .. math::

      F_0&=1\\
      &\le 2^0.

   For :math:`n=1`, we have that

   .. math::

      F_1&=1\\
      &\le 2^1.

   Let :math:`k` be a natural number and suppose that :math:`F_k\le 2^k` and
   :math:`F_{k+1}\le 2^{k+1}`.  Then

   .. math::

      F_{k+2}&=F_{k+1}+F_k\\
      &\le 2^{k+1}+2^k\\
      &\le 2^{k+1}+2^k+2^k\\
      &= 2^{k+1}+2^{k+1}\\
      &= 2^{k+2}.

.. code-block:: lean

   example (n : ℕ) : F n ≤ 2 ^ n := by
     two_step_induction n with k IH1 IH2
     · calc F 0 = 1 := by rw [F]
         _ ≤ 2 ^ 0 := by numbers
     · calc F 1 = 1 := by rw [F]
         _ ≤ 2 ^ 1 := by numbers
     · calc F (k + 2) = F (k + 1) + F k := by rw [F]
         _ ≤ 2 ^ (k + 1) + 2 ^ k := by rel [IH1, IH2]
         _ ≤ 2 ^ (k + 1) + 2 ^ k + 2 ^ k := by extra
         _ = 2 ^ (k + 2) := by ring

Example
~~~~~~~

.. admonition:: Problem

   Show [#]_ that the Fibonacci sequence :math:`(F_n)` satisfies: for all natural numbers :math:`n`,

   .. math::

      F_{n+1}^2-F_{n+1}F_n-F_n^2=-(-1)^n.

.. admonition:: Solution

   We prove this by induction on :math:`n`.  First,

   .. math::

      F_1^2-F_1F_0-F_0^2&=1^2-1\cdot 1-1^2\\
      &=-(-1)^0.

   Now, let :math:`k` be a natural number and suppose that
   :math:`F_{k+1}^2-F_{k+1}F_k-F_k^2=-(-1)^k`. Then

   .. math::

      F_{k+2}^2-F_{k+2}F_{k+1}-F_{k+1}^2
      &=(F_{k+1}+F_k)^2-(F_{k+1}+F_k)F_{k+1}-F_{k+1}^2\\
      &=-(F_{k+1}^2-F_{k+1}F_k-F_k^2)\\
      &=-(-(-1)^k)\\
      &=-(-1)^{k+1}.

.. code-block:: lean

   example (n : ℕ) : F (n + 1) ^ 2 - F (n + 1) * F n - F n ^ 2 = - (-1) ^ n := by
     simple_induction n with k IH
     · calc F 1 ^ 2 - F 1 * F 0 - F 0 ^ 2 = 1 ^ 2 - 1 * 1 - 1 ^ 2 := by rw [F, F]
         _ = - (-1) ^ 0 := by numbers
     · calc F (k + 2) ^ 2 - F (k + 2) * F (k + 1) - F (k + 1) ^ 2
           = (F (k + 1) + F k) ^ 2 - (F (k + 1) + F k) * F (k + 1)
               - F (k + 1) ^ 2 := by rw [F]
         _ = - (F (k + 1) ^ 2 - F (k + 1) * F k - F k ^ 2) := by ring
         _ = - -(-1) ^ k := by rw [IH]
         _ = -(-1) ^ (k + 1) := by ring

.. _two_step_starting_point:

Example
~~~~~~~

We have so far seen simple induction, induction from a specified starting point, and two-step
induction. It may not surprise you to learn that it is also valid to perform two-step induction from
a specified starting point.

Consider the sequence :math:`(d_n)` defined recursively by,

   .. math::

      d_0&=3\\
      d_1&=1\\
      \text{for }n:\mathbb{N},\quad d_{n+2}&=3d_{n+1}+5d_n.

.. code-block:: lean

   def d : ℕ → ℤ
     | 0 => 3
     | 1 => 1
     | k + 2 => 3 * d (k + 1) + 5 * d k

.. admonition:: Problem

   Show that for all sufficiently large natural numbers :math:`n`, :math:`d_n \ge 4^n`.

To start this problem, you might experiment by calculating the first few terms, by hand or in Lean.

.. code-block:: lean

   #eval d 2 -- infoview displays `18`
   #eval d 3 -- infoview displays `59`
   #eval d 4 -- infoview displays `267`
   #eval d 5 -- infoview displays `1096`
   #eval d 6 -- infoview displays `4623`
   #eval d 7 -- infoview displays `19349`

Likewise, you can calculate the first few powers of 4, by hand or in Lean.

.. code-block:: lean

   #eval 4 ^ 2 -- infoview displays `16`
   #eval 4 ^ 3 -- infoview displays `64`
   #eval 4 ^ 4 -- infoview displays `256`
   #eval 4 ^ 5 -- infoview displays `1024`
   #eval 4 ^ 6 -- infoview displays `4096`
   #eval 4 ^ 7 -- infoview displays `16384`

Based on this limited sample, it looks like :math:`d_n` overtakes :math:`4^n` at :math:`n=4`.  So
let's try an induction starting at 4.

.. admonition:: Solution

   We will show this for all natural numbers :math:`n\geq 4`.

   For :math:`n=4`, we have that

   .. math::

      d_4&=267\\
      &\ge 4^4.

   For :math:`n=5`, we have that

   .. math::

      d_5&=1096\\
      &\ge 4^5.

   Let :math:`k` be a natural number and suppose that :math:`d_k\ge 4^k` and
   :math:`d_{k+1}\ge 4^{k+1}`.  Then we have that

   .. math::

      d_{k+2}&=3d_{k+1}+5d_k\\
      &\ge 3 \cdot 4^{k+1}+5 \cdot 4^k\\
      &= 16 \cdot 4^k + 4 ^ k\\
      &\geq 16 \cdot 4^k\\
      &= 4^{k+2}.

In Lean, we can use the tactic ``two_step_induction_from_starting_point`` for this style of
argument.

.. code-block:: lean

   example : forall_sufficiently_large n : ℕ, d n ≥ 4 ^ n := by
     dsimp
     use 4
     intro n hn
     two_step_induction_from_starting_point n, hn with k hk IH1 IH2
     · calc d 4 = 267 := by rfl
         _ ≥ 4 ^ 4 := by numbers
     · calc d 5 = 1096 := by rfl
         _ ≥ 4 ^ 5 := by numbers
     calc d (k + 2) = 3 * d (k + 1) + 5 * d k := by rw [d]
       _ ≥ 3 * 4 ^ (k + 1) + 5 * 4 ^ k := by rel [IH1, IH2]
       _ = 16 * 4 ^ k + 4 ^ k := by ring
       _ ≥ 16 * 4 ^ k := by extra
       _ = 4 ^ (k + 2) := by ring

Exercises
~~~~~~~~~

1. Consider the sequence :math:`(b_n)` defined recursively by,

   .. math::

      b_0&=0\\
      b_1&=1\\
      \text{for }n:\mathbb{N},\quad b_{n+2}&=5b_{n+1}-6b_n.

   Prove that for all natural numbers :math:`n`, :math:`b_n=3^n - 2 ^ n`.

   .. code-block:: lean

      def b : ℕ → ℤ
        | 0 => 0
        | 1 => 1
        | n + 2 => 5 * b (n + 1) - 6 * b n

      example (n : ℕ) : b n = 3 ^ n - 2 ^ n := by
        sorry

2. Consider the sequence :math:`(c_n)` defined recursively by,

   .. math::

      c_0&=3\\
      c_1&=2\\
      \text{for }n:\mathbb{N},\quad c_{n+2}&=4c_n.

   Prove that for all natural numbers :math:`n`, :math:`c_n=2\cdot 2^n+(-2)^n`.

   .. code-block:: lean

      def c : ℕ → ℤ
        | 0 => 3
        | 1 => 2
        | n + 2 => 4 * c n

      example (n : ℕ) : c n = 2 * 2 ^ n + (-2) ^ n := by
        sorry

3. Consider the sequence :math:`(t_n)` defined recursively by,

   .. math::

      t_0&=5\\
      t_1&=7\\
      \text{for }n:\mathbb{N},\quad t_{n+2}&=2t_{n+1}-t_n.

   Prove that for all natural numbers :math:`n`, :math:`t_n=2n+5`.

   .. code-block:: lean

      def t : ℕ → ℤ
        | 0 => 5
        | 1 => 7
        | n + 2 => 2 * t (n + 1) - t n

      example (n : ℕ) : t n = 2 * n + 5 := by
        sorry

4. Consider the sequence :math:`(q_n)` defined recursively by,

   .. math::

      q_0&=1\\
      q_1&=2\\
      \text{for }n:\mathbb{N},\quad q_{n+2}&=2q_{n+1}-q_n+6n + 6.

   Prove that for all natural numbers :math:`n`, :math:`q_n=n^3+1`.

   .. code-block:: lean

      def q : ℕ → ℤ
        | 0 => 1
        | 1 => 2
        | n + 2 => 2 * q (n + 1) - q n + 6 * n + 6

      example (n : ℕ) : q n = (n:ℤ) ^ 3 + 1 := by
        sorry

5. Consider the sequence :math:`(s_n)` defined recursively by,

   .. math::

      s_0&=2\\
      s_1&=3\\
      \text{for }n:\mathbb{N},\quad s_{n+2}&=2s_{n+1}+3s_n.

   Prove that for all natural numbers :math:`m`, :math:`s_m` is congruent to either 2 or 3
   modulo 5.

   .. code-block:: lean

      def s : ℕ → ℤ
        | 0 => 2
        | 1 => 3
        | n + 2 => 2 * s (n + 1) + 3 * s n

      example (m : ℕ) : s m ≡ 2 [ZMOD 5] ∨ s m ≡ 3 [ZMOD 5] := by
        sorry

6. Consider the sequence :math:`(p_n)` defined recursively by,

   .. math::

      p_0&=2\\
      p_1&=3\\
      \text{for }n:\mathbb{N},\quad p_{n+2}&=6p_{n+1}-p_n.

   Prove that for all natural numbers :math:`m\geq 1`, :math:`p_m` is congruent to either 2 or 3
   modulo 7.

   .. code-block:: lean

      def p : ℕ → ℤ
        | 0 => 2
        | 1 => 3
        | n + 2 => 6 * p (n + 1) - p n

      example (m : ℕ) : p m ≡ 2 [ZMOD 7] ∨ p m ≡ 3 [ZMOD 7] := by
        sorry

7. Consider the sequence :math:`(r_n)` defined recursively by,

   .. math::

      r_0&=2\\
      r_1&=0\\
      \text{for }n:\mathbb{N},\quad r_{n+2}&=2r_{n+1}+r_n.

   Prove that for all sufficiently large natural numbers :math:`n`, it is true that
   :math:`r_n\geq 2^n`.

   .. code-block:: lean

      def r : ℕ → ℤ
        | 0 => 2
        | 1 => 0
        | n + 2 => 2 * r (n + 1) + r n

      example : forall_sufficiently_large n : ℕ, r n ≥ 2 ^ n := by
        sorry

8. Show that the Fibonacci sequence :math:`(F_n)` satisfies: for all sufficiently large natural
   numbers :math:`n`, :math:`0.4 \cdot 1.6^n < F_n < 0.5 \cdot 1.7^n`.

   .. code-block:: lean

      example : forall_sufficiently_large n : ℕ,
          (0.4:ℚ) * 1.6 ^ n < F n ∧ F n < (0.5:ℚ) * 1.7 ^ n := by
        sorry

.. rubric:: Footnotes

.. [#] Example adapted from Hammack,
   `Book of Proof <https://archive.org/details/book-of-proof-3rd-edition-2018-richard-hammack>`_, Section 10.5.
