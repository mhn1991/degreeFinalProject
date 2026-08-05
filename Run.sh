#!/bin/sh
#compile function

cargo build --release
for file in "CNF"/*
do
for i in {1..10}
do
# it will get the time that process executed                                                                                      
MYTIME="$( sh -c "TIMEFORMAT='%R'; time  target/release/glucose --core $file &> /dev/null" 2>&1)"
#split time and return it as a list                                                                                               
times=($MYTIME)
MY_EX_Time=${times[0]}
#get the execution time                                                                                                      
echo "myprog,"$MY_EX_Time >> Core.csv
done
done

for file in "CNF"/*
do
for i in {1..10}
do
# it will get the time that process executed                                                                                     \
                                                                                                                                  
MYTIME="$( sh -c "TIMEFORMAT='%R'; time  target/release/glucose --asymm  $file &> /dev/null" 2>&1)"
#split time and return it as a list                                                                                              \
                                                                                                                                  
times=($MYTIME)
MY_EX_Time=${times[0]}
#get the execution time                                                                                                           
echo "myprog,"$MY_EX_Time >> aymm.csv
done
done


for file in "CNF"/*
do
for i in {1..1}
do
# it will get the time that process executed                                                                                    
MYTIME="$( sh -c "TIMEFORMAT='%R'; time  target/release/glucose --rnd-init  $file &> /dev/null" 2>&1)"
#split time and return it as a list                                                                                                                                       
times=($MYTIME)
MY_EX_Time=${times[0]}
#get the execution time                                                                                                                                                                                                                                         
echo "myprog,"$MY_EX_Time >> rnd.csv
done
done


for file in "CNF"/*
do
for i in {1..1}
do
# it will get the time that process executed
MYTIME="$( sh -c "TIMEFORMAT='%R'; time  target/release/glucose --asymm --rnd-init $file &> /dev/null" 2>&1)"
#split time and return it as a list
times=($MYTIME)
#get the execution time
MY_EX_Time=${times[0]}

GTIME="$(sh -c "TIMEFORMAT='%R'; time ./glucose $file &> /dev/null" 2>&1)"
gtimes=($GTIME)
G_Time=${gtimes[0]}
echo "myprog,"$MY_EX_Time",glucose,"$G_Time >> output.csv 
done
done