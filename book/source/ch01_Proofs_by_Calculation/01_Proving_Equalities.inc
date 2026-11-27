.. _proving_equalities:

Proving equalities
------------------

.. _1_1_1:

Example
~~~~~~~

We start with proofs of equalities.  Here is a typical example of the technique mentioned.

.. admonition:: Problem

   Let :math:`a` and :math:`b` be rational numbers and suppose that
   :math:`a - b = 4` and :math:`ab=1`.  Show that :math:`(a+b)^2=20`.

.. admonition:: Solution

   .. math::

      (a+b)^2
      &=(a-b)^2+4ab\\
      &=4^2+4\cdot 1\\
      &=20.

We call the above proof a *proof by calculation*.  The goal was to show that :math:`(a+b)^2=20`,
and we established this by writing down a chain of equalities,
which starts with the expression :math:`(a+b)^2` (top left) and ends with
:math:`20` (bottom right).  The proof, implicitly, has three steps:

1.
:math:`\underline{\text{Proof that }(a+b)^2=(a-b)^2+4ab}`: this is a purely algebraic
rearrangement -- after expanding out and simplifying, both sides are
the same quantity, :math:`a^2+2ab+b^2`.

2.
:math:`\underline{\text{Proof that }(a-b)^2+4ab=4^2+4\cdot 1}`: this is a pure substitution
step, using the known facts that :math:`a-b=4` and :math:`ab=1`.

3.
:math:`\underline{\text{Proof that }4^2+4\cdot 1=20}`: this is another purely algebraic step.

This is the most common style of presenting an equality proof in advanced
mathematics textbooks and in research mathematics.  There is a trade-off:  it usually takes
more work for you, the writer, of the proof, to organize a proof in this
style, but the resulting proof is short and easy to check, which is courteous
to your readers.

In :numref:`Section %s <tips_and_tricks>` we will discuss the question of how to come up with a proof
in this style.  For now, let's focus on how to understand them.

.. _1_1_2:

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`r` and :math:`s` be real numbers, and suppose that
   :math:`r + 2 s = -1` and :math:`s = 3`.
   Prove that :math:`r = -7`.

.. admonition:: Solution

   .. math::

      r
      &= (r + 2s) - 2s \\
      &= -1 - 2s\\
      &= -1 - 2 \cdot 3 \\
      &= - 7.

This proof implicitly has four steps,
which successively transform the left-hand side, :math:`r`, to the right-hand side,
:math:`-7`:

1.
:math:`\underline{\text{Proof that }r=(r+2s)-2s}`: a purely algebraic rearrangement.

2.
:math:`\underline{\text{Proof that }(r+2s)-2s=-1 - 2s}`: this is a pure substitution step,
using the known fact that :math:`r + 2 s = -1`.

2.
:math:`\underline{\text{Proof that }-1-2s=-1 - 2 \cdot 3}`: this is a pure substitution step,
using the known fact that :math:`s = 3`.

4.
:math:`\underline{\text{Proof that }-1 - 2 \cdot 3=-7}`: this is another purely algebraic step.

You might wonder what flexibility there is in presenting a proof in this style.
It is common to put each expression of the proof on its own line, so that the
first expression isn't all alone on the left.  This is certainly acceptable,
and is useful if the expressions involved are very long, so the extra space
is needed.

.. admonition:: Solution

   .. math::

      &r \\
      &= (r + 2s) - 2s \\
      &= -1 - 2s\\
      &= -1 - 2 \cdot 3 \\
      &= - 7.

Sometimes students are tempted to omit the equals signs, or to put the
equals signs at the right.  This is very unconventional; don't do this!

.. image:: /_static/cross_1.1_1.png
   :width: 120px
   :align: center

.. image:: /_static/cross_1.1_2.png
   :width: 120px
   :align: center

Finally, notice that the calculations end with a period.
The whole calculation is considered to be a single sentence, and the period ends it.

.. _1_1_3:

Example
~~~~~~~

The next example again follows a pattern of algebra, substitution, algebra.
Check each step in your head.

.. admonition:: Problem

   Let :math:`a`, :math:`b`, :math:`m` and :math:`n` be integers,
   and suppose that :math:`b^2=2a^2` and :math:`am+bn=1`.  Show that
   :math:`(2an+bm)^2=2`.

.. admonition:: Solution

   .. math::

      (2an + bm) ^ 2
      &= 2(am + bn) ^ 2 + (m ^ 2 - 2n ^ 2) (b ^ 2 - 2 a ^ 2) \\
      &= 2 \cdot 1 ^ 2 + (m ^ 2 - 2n ^ 2) (2a ^ 2 - 2a ^ 2) \\
      & = 2.

In this case, the algebra required in the first step,

.. math::

   (2an + bm) ^ 2= 2(am + bn) ^ 2 + (m ^ 2 - 2n ^ 2) (b ^ 2 - 2 a ^ 2),

is very extensive.  (This fact is known as
`Brahmagupta's identity <https://en.wikipedia.org/wiki/Brahmagupta%27s_identity>`_, named for
the Indian mathematician who discovered it in c. 628 CE.) You might
optionally choose to help your reader by providing several intermediate steps,
each one of which can be checked by a simpler algebraic calculation.

.. admonition:: Solution

   .. math::

      (2an + bm) ^ 2
      &=4a^2n^2+4anbm+b^2m^2\\
      &=2(a^2m^2+2anbm+b^2n^2)+(4a^2n^2+b^2m^2-2a^2m^2-2b^2n^2)\\
      &= 2(am + bn) ^ 2 + (m ^ 2 - 2n ^ 2) (b ^ 2 - 2 a ^ 2) \\
      &= 2 \cdot 1 ^ 2 + (m ^ 2 - 2n ^ 2) (2a ^ 2 - 2a ^ 2) \\
      & = 2.

.. _1_1_4:

Example
~~~~~~~

Here is one more example.  Again, check each step in your head. Notice that
you might be tempted to start on this problem by "solving for" :math:`a` and
:math:`f`, with :math:`a=bc/d` and :math:`f = de/c`.  But this actually would
make the solution more complicated, by introducing unnecessary case splits
depending on whether or not :math:`d=0` and :math:`c=0`.  The proof by direct
calculation avoids these case splits.

.. admonition:: Problem

   Let :math:`a`, :math:`b`, :math:`c`, :math:`d`, :math:`e` and :math:`f` be
   integers, and suppose that
   :math:`ad = bc` and :math:`cf=de`.  Show that :math:`d(af - be) = 0`.

.. admonition:: Solution

   .. math::

      d(af - be)
      &= (ad)  f - dbe \\
      &= (bc)  f - dbe \\
      &= b (cf) - dbe \\
      &= b (d e) - dbe \\
      &= 0.
